import Mathlib.Combinatorics.Hindman
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Bergelson--Moreira, Conjecture 6.5

The construction uses a different prime for each width and repeats every
width at arbitrarily large scales and lengths. The ultrafilter proof below
uses minimal idempotents and their topological closure, not merely the
separate notions of additive and multiplicative centrality.
-/

open Set Filter
open scoped Classical
noncomputable section

namespace DCSetCounterexample

attribute [local instance] Ultrafilter.mul Ultrafilter.add
attribute [local instance] Ultrafilter.semigroup Ultrafilter.addSemigroup
set_option linter.toAdditiveGenerateName false

/- The two arithmetic inputs from the account's earlier 6.4 file. -/
theorem account_prime_factor_mod_four {n p : ℕ} (hp : p.Prime)
    (hne : p ≠ 2) (hd : p ∣ n ^ 2 + 1) : p % 4 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (n ^ 2 + 1) p).mpr hd
  have hsq : (n : ZMod p)^2 + 1 = 0 := by simpa using hz
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hsq)
  have h2 := hp.mod_two_eq_one_iff_ne_two.mpr hne
  omega

theorem fresh_prime (B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧ p % 4 = 1 := by
  let n := (B+2).factorial
  have hn : 0 < n := Nat.factorial_pos _
  have hne : n^2+1 ≠ 1 := by nlinarith
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have hlarge : B+2 < p := by
    by_contra! hle
    have hpn : p ∣ n := Nat.dvd_factorial hp.pos hle
    have hp2 : p ∣ n^2 := dvd_pow hpn (by decide : 2 ≠ 0)
    have hd1 : p ∣ 1 := by simpa using Nat.dvd_sub hd hp2
    exact hp.not_dvd_one hd1
  exact ⟨p, by omega, hp, account_prime_factor_mod_four hp (by omega) hd⟩

def edge (n m : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
    ((x+y = n ∧ x*y = m) ∨ (x+y = m ∧ x*y = n))

theorem edge_symm {n m : ℕ} (h : edge n m) : edge m n := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  exact ⟨x,y,hx,hy,he.symm⟩

theorem sum_le_product_add_one {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x+y ≤ x*y+1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  nlinarith

theorem edge_upper {n m : ℕ} (h : edge n m) : n ≤ m^2+1 := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h1 := sum_le_product_add_one hx hy
    have hmul : 0 < x*y := Nat.mul_pos hx hy
    nlinarith
  · have h1 : x*y ≤ (x+y)*(x+y) := Nat.mul_le_mul (by omega) (by omega)
    simpa [pow_two] using h1.trans (Nat.le_add_right _ 1)

/-! ## Exact block construction -/

/-- Fixed prime for each width. -/
def q (n : ℕ) : ℕ := Nat.find (fresh_prime (4*n))

theorem q_spec (n : ℕ) : 4*n < q n ∧ (q n).Prime ∧ q n % 4 = 1 :=
  Nat.find_spec (fresh_prime (4*n))

theorem q_pos (n : ℕ) : 0 < q n := (q_spec n).2.1.pos

def width (i : ℕ) : ℕ := (Nat.unpair i).1 + 1
def len (i : ℕ) : ℕ := (Nat.unpair i).2 + 1

theorem width_pos (i : ℕ) : 0 < width i := by simp [width]
theorem len_pos (i : ℕ) : 0 < len i := by simp [len]

def start : ℕ → ℕ
  | 0 => len 0 + 3
  | i+1 => len (i+1) + 3 + (width i * q (width i) * (start i + len i))^2

def upper (i : ℕ) : ℕ := width i * q (width i) * (start i + len i)

theorem len_lt_start (i : ℕ) : len i < start i := by
  cases i with
  | zero => simp [start]
  | succ i => simp only [start]; omega

theorem start_pos (i : ℕ) : 0 < start i := by
  have := len_lt_start i
  omega

theorem start_le_upper (i : ℕ) : start i ≤ upper i := by
  unfold upper
  exact (Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (width_pos i) (q_pos _)))

theorem upper_pos (i : ℕ) : 0 < upper i := (start_pos i).trans_le (start_le_upper i)

theorem upper_sq_lt_start_succ (i : ℕ) : upper i ^ 2 + 1 < start (i+1) := by
  simp only [start, upper]
  omega

theorem upper_strictMono : StrictMono upper := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h : upper i ≤ upper i^2+1 := by nlinarith
  exact (h.trans_lt (upper_sq_lt_start_succ i)).trans_le (start_le_upper _)

theorem earlier_upper_sq_lt_start {i j : ℕ} (hij : i < j) :
    upper i^2+1 < start j := by
  cases j with
  | zero => omega
  | succ j =>
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left (upper_strictMono.monotone (by omega)) 2) 1).trans_lt
      (upper_sq_lt_start_succ j)

/-- All positive elements in the `i`th bounded-ratio block. -/
def block (i : ℕ) : Set ℕ+ :=
  {z | ∃ a t : ℕ, 0 < a ∧ a ≤ width i ∧ start i ≤ t ∧ t ≤ start i + len i ∧
    z.val = a * q (width i) * t}

def E : Set ℕ+ := ⋃ i, block i

theorem block_bounds {i : ℕ} {z : ℕ+} (hz : z ∈ block i) :
    q (width i) * start i ≤ z.val ∧ z.val ≤ upper i := by
  obtain ⟨a,t,ha,haw,ht,ht',hz'⟩ := hz
  rw [hz']
  exact ⟨Nat.mul_le_mul (Nat.le_mul_of_pos_left _ ha) ht,
    Nat.mul_le_mul (Nat.mul_le_mul_right _ haw) ht'⟩

theorem block_prime_dvd {i : ℕ} {z : ℕ+} (hz : z ∈ block i) : q (width i) ∣ z.val := by
  obtain ⟨a,t,_,_,_,_,hz'⟩ := hz
  exact ⟨a*t, by rw [hz']; ring⟩

theorem within_block_no_pair {i : ℕ} {x y : ℕ+}
    (hs : x+y ∈ block i) (hp : x*y ∈ block i) : False := by
  let p := q (width i)
  have hprime : p.Prime := (q_spec _).2.1
  have hlarge : 4 * width i < p := (q_spec _).1
  have hds : p ∣ x.val+y.val := block_prime_dvd hs
  have hdp : p ∣ x.val*y.val := block_prime_dvd hp
  have hdxdy : p ∣ x.val ∧ p ∣ y.val := by
    rcases hprime.dvd_mul.mp hdp with hdx | hdy
    · exact ⟨hdx, (Nat.dvd_add_iff_right hdx).mpr hds⟩
    · exact ⟨(Nat.dvd_add_iff_left hdy).mpr hds, hdy⟩
  have hx : p ≤ x.val := Nat.le_of_dvd x.pos hdxdy.1
  have hy : p ≤ y.val := Nat.le_of_dvd y.pos hdxdy.2
  have hxy : p*(x.val+y.val) ≤ 2*(x.val*y.val) := by
    have h1 := Nat.mul_le_mul_right y.val hx
    have h2 := Nat.mul_le_mul_right x.val hy
    rw [Nat.mul_comm y.val x.val] at h2
    rw [Nat.mul_add]
    omega
  have hb1 : p * start i ≤ x.val+y.val := (block_bounds hs).1
  have hb2 : x.val*y.val ≤ upper i := (block_bounds hp).2
  have hU : upper i ≤ 2 * width i * (p * start i) := by
    have ht : start i + len i ≤ 2 * start i := by have := len_lt_start i; omega
    calc
      upper i = width i * p * (start i+len i) := rfl
      _ ≤ width i * p * (2 * start i) := Nat.mul_le_mul_left _ ht
      _ = 2 * width i * (p * start i) := by ring
  have hgap : 4 * width i * (p * start i) < p * (p * start i) :=
    Nat.mul_lt_mul_of_pos_right hlarge (Nat.mul_pos hprime.pos (start_pos i))
  have hchain : p*(p*start i) ≤ 4*width i*(p*start i) := calc
    _ ≤ p*(x.val+y.val) := Nat.mul_le_mul_left _ hb1
    _ ≤ 2*(x.val*y.val) := hxy
    _ ≤ 2*upper i := Nat.mul_le_mul_left _ hb2
    _ ≤ 2*(2 * width i * (p * start i)) := Nat.mul_le_mul_left _ hU
    _ = _ := by ring
  exact (not_lt_of_ge hchain) hgap

theorem block_no_edge {i : ℕ} {s v : ℕ+} (hs : s ∈ block i) (hv : v ∈ block i) :
    ¬ edge s.val v.val := by
  rintro ⟨x,y,hx,hy,h⟩
  let a : ℕ+ := ⟨x,hx⟩
  let b : ℕ+ := ⟨y,hy⟩
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have h1' : a+b=s := PNat.eq h1
    have h2' : a*b=v := PNat.eq h2
    exact within_block_no_pair (h1' ▸ hs) (h2' ▸ hv)
  · have h1' : a+b=v := PNat.eq h1
    have h2' : a*b=s := PNat.eq h2
    exact within_block_no_pair (h1' ▸ hv) (h2' ▸ hs)

theorem between_blocks_no_edge {i j : ℕ} {s v : ℕ+} (hij : i < j)
    (hs : s ∈ block i) (hv : v ∈ block j) : ¬ edge s.val v.val := by
  intro he
  have h1 := edge_upper (edge_symm he)
  have h2 := (block_bounds hs).2
  have h3 := (block_bounds hv).1
  have h4 : start j ≤ q (width j)*start j := Nat.le_mul_of_pos_left _ (q_pos _)
  have h5 := earlier_upper_sq_lt_start hij
  have h6 := Nat.add_le_add_right (Nat.pow_le_pow_left h2 2) 1
  omega

theorem E_no_edge {s v : ℕ+} (hs : s ∈ E) (hv : v ∈ E) : ¬ edge s.val v.val := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hs
  obtain ⟨j,hj⟩ := mem_iUnion.mp hv
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact between_blocks_no_edge hij hi hj
  · exact block_no_edge hi hj
  · exact fun he => between_blocks_no_edge hji hj hi (edge_symm he)

theorem E_avoids_sum_product (x y : ℕ+) : ¬ (x+y ∈ E ∧ x*y ∈ E) := by
  rintro ⟨hs,hp⟩
  exact E_no_edge hs hp ⟨x.val,y.val,x.pos,y.pos,Or.inl ⟨rfl,rfl⟩⟩

/-! ## Minimal idempotents in compact right-topological semigroups -/

/-- Idempotent in a minimal left ideal, expressed by the equivalent
    algebraic reachability criterion. -/
@[to_additive IsMinAddIdem]
def IsMinMulIdem {M : Type*} [Semigroup M] (p : M) : Prop :=
  p*p=p ∧ ∀ q : M, ∃ r : M, r*(q*p)=p

@[to_additive IsAddLeftIdeal]
def IsMulLeftIdeal {M : Type*} [Semigroup M] (L : Set M) : Prop :=
  L.Nonempty ∧ ∀ a b : M, b ∈ L → a*b ∈ L

@[to_additive IsMinAddLeftIdeal]
def IsMinMulLeftIdeal {M : Type*} [Semigroup M] (L : Set M) : Prop :=
  IsMulLeftIdeal L ∧ ∀ J : Set M, IsMulLeftIdeal J → J ⊆ L → L ⊆ J

/-- The reachability definition is exactly the usual minimal-left-ideal
    definition, with no compactness or closedness restriction on competitors. -/
@[to_additive minAddIdem_iff_minAddLeftIdeal]
theorem minMulIdem_iff_minMulLeftIdeal {M : Type*} [Semigroup M] (p : M) :
    IsMinMulIdem p ↔ p*p=p ∧ ∃ L, IsMinMulLeftIdeal L ∧ p ∈ L := by
  constructor
  · rintro ⟨hi,hm⟩
    refine ⟨hi,range (·*p),⟨⟨⟨p,⟨p,hi⟩⟩,?_⟩,?_⟩,⟨p,hi⟩⟩
    · rintro a _ ⟨b,rfl⟩
      exact ⟨a*b,mul_assoc _ _ _⟩
    · intro J hJ hsub
      obtain ⟨x,hx⟩ := hJ.1
      obtain ⟨q,hq⟩ := hsub hx
      change q*p=x at hq
      obtain ⟨r,hr⟩ := hm q
      have hpJ : p ∈ J := by rw [← hr, hq]; exact hJ.2 r x hx
      rintro _ ⟨s,rfl⟩
      exact hJ.2 s p hpJ
  · rintro ⟨hi,L,hL,hp⟩
    refine ⟨hi,?_⟩
    intro q
    have hqp : q*p ∈ L := hL.1.2 q p hp
    have hsub : range (·*(q*p)) ⊆ L := by
      rintro _ ⟨r,rfl⟩
      exact hL.1.2 r _ hqp
    have hleft : IsMulLeftIdeal (range (·*(q*p))) := by
      refine ⟨⟨_,⟨p,rfl⟩⟩,?_⟩
      rintro a _ ⟨b,rfl⟩
      exact ⟨a*b,mul_assoc _ _ _⟩
    exact hL.2 _ hleft hsub hp

@[to_additive minAddIdem_in_closed_left_ideal]
theorem minMulIdem_in_closed_left_ideal {M : Type*} [Semigroup M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] (hc : ∀ r : M, Continuous (· * r))
    (J : Set M) (hJ : IsClosed J) (hne : J.Nonempty)
    (hleft : ∀ a b : M, b ∈ J → a*b ∈ J) : ∃ p ∈ J, IsMinMulIdem p := by
  let S : Set (Set M) := {N | IsClosed N ∧ N.Nonempty ∧ N ⊆ J ∧
    ∀ a b : M, b ∈ N → a*b ∈ N}
  have hS : J ∈ S := ⟨hJ,hne,Subset.rfl,hleft⟩
  have hminimal : ∃ N, Minimal (· ∈ S) N := by
    apply zorn_superset
    intro c hcs hc'
    by_cases hcn : c.Nonempty
    · refine ⟨⋂₀ c, ⟨isClosed_sInter fun t ht => (hcs ht).1, ?_, ?_, ?_⟩,
        fun t ht => sInter_subset_of_mem ht⟩
      · convert @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          _ _ _ hcn.coe_sort ((↑) : c → Set M) ?_ ?_ ?_ ?_ using 1
        · exact Set.sInter_eq_iInter
        · exact DirectedOn.directed_val (IsChain.directedOn hc'.symm)
        · exact fun i => (hcs i.prop).2.1
        · exact fun i => (hcs i.prop).1.isCompact
        · exact fun i => (hcs i.prop).1
      · obtain ⟨t,ht⟩ := hcn
        exact (sInter_subset_of_mem ht).trans (hcs ht).2.2.1
      · intro a b hb
        exact mem_sInter.mpr (fun t ht => (hcs ht).2.2.2 a b (mem_sInter.mp hb t ht))
    · have he : c = ∅ := not_nonempty_iff_eq_empty.mp hcn
      refine ⟨J,hS,?_⟩
      simp [he]
  obtain ⟨N,hN⟩ := hminimal
  obtain ⟨Nclosed,Nne,Nsub,Nleft⟩ := hN.prop
  obtain ⟨p,hp,hidem⟩ := exists_idempotent_in_compact_subsemigroup hc N Nne
    Nclosed.isCompact (fun a _ b hb => Nleft a b hb)
  refine ⟨p,Nsub hp,hidem,?_⟩
  intro a
  have hap := Nleft a p hp
  have hra : range (fun r : M => r*(a*p)) = N := by
    apply hN.eq_of_subset
    · refine ⟨(isCompact_range (hc _)).isClosed, ⟨_,⟨p,rfl⟩⟩, ?_, ?_⟩
      · rintro _ ⟨r,rfl⟩
        exact Nsub (Nleft r _ hap)
      · rintro b _ ⟨r,rfl⟩
        exact ⟨b*r,mul_assoc _ _ _⟩
    · rintro _ ⟨r,rfl⟩
      exact Nleft r _ hap
  rwa [← hra] at hp

/-! ## Ultrafilter algebra and additive minimality -/

@[to_additive uMap_add]
theorem uMap_mul {M N : Type*} [Mul M] [Mul N] (f : M → N)
    (hf : ∀ x y, f (x*y) = f x * f y) (u v : Ultrafilter M) :
    (u*v).map f = u.map f * v.map f := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro P
  simp only [Ultrafilter.coe_map, Filter.eventually_map, Ultrafilter.eventually_mul, hf]

@[to_additive pure_add_eq_map]
theorem pure_mul_eq_map {M : Type*} [Mul M] (a : M) (u : Ultrafilter M) :
    (pure a : Ultrafilter M) * u = u.map (fun b => a*b) := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro P
  simp only [Ultrafilter.eventually_mul, Ultrafilter.coe_pure, Filter.eventually_pure,
    Ultrafilter.coe_map, Filter.eventually_map]

@[to_additive pure_add]
theorem pure_mul {M : Type*} [Mul M] (a b : M) :
    (pure a : Ultrafilter M) * (pure b : Ultrafilter M) = pure (a*b) := by
  rw [pure_mul_eq_map, Ultrafilter.map_pure]

theorem continuous_uMap {M N : Type*} (f : M → N) :
    Continuous (Ultrafilter.map f) := by
  apply ultrafilterBasis_is_basis.continuous_iff.2
  rintro _ ⟨s,rfl⟩
  exact ultrafilter_isOpen_basic (f ⁻¹' s)

/-- Nonprincipality is explicit in the authors' definition. -/
def Nonprincipal {M : Type*} (p : Ultrafilter M) : Prop :=
  ∀ a : M, p ≠ pure a

theorem singleton_mem_iff_pure {M : Type*} (p : Ultrafilter M) (a : M) :
    ({a} : Set M) ∈ p ↔ p = pure a := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton a) h
    simpa only [Set.mem_singleton_iff.mp hb] using he
  · intro h
    rw [h]
    exact Ultrafilter.mem_pure.mpr (Set.mem_singleton a)

theorem nonprincipal_closed {M : Type*} : IsClosed {p : Ultrafilter M | Nonprincipal p} := by
  have he : {p : Ultrafilter M | Nonprincipal p} =
      ⋂ a : M, {p : Ultrafilter M | ({a} : Set M) ∈ p}ᶜ := by
    ext p
    simp only [Nonprincipal,mem_setOf_eq,mem_iInter,mem_compl_iff,singleton_mem_iff_pure]
  rw [he]
  exact isClosed_iInter (fun a => (ultrafilter_isOpen_basic ({a} : Set M)).isClosed_compl)

theorem nonprincipal_map {M N : Type*} {f : M → N} (hf : Function.Injective f)
    {p : Ultrafilter M} (hp : Nonprincipal p) : Nonprincipal (p.map f) := by
  intro b hb
  have h : f ⁻¹' ({b} : Set N) ∈ p := Ultrafilter.mem_map.mp ((singleton_mem_iff_pure _ _).mpr hb)
  obtain ⟨a,ha⟩ := Ultrafilter.nonempty_of_mem h
  have he : f ⁻¹' ({b} : Set N) = {a} := by
    ext x
    have hh : f a = b := ha
    change f x = b ↔ x = a
    rw [← hh]
    exact hf.eq_iff
  rw [he] at h
  exact hp a ((singleton_mem_iff_pure _ _).mp h)

theorem positive_add_idem_nonprincipal {p : Ultrafilter ℕ+} (hp : p+p=p) : Nonprincipal p := by
  intro a ha
  rw [ha,pure_add] at hp
  have he := Ultrafilter.pure_injective hp
  have hn : a.val+a.val=a.val := congrArg PNat.val he
  have hpos := a.pos
  omega

def dilate (k : ℕ+) (u : Ultrafilter ℕ+) : Ultrafilter ℕ+ := u.map (fun x => k*x)

theorem dilate_add (k : ℕ+) (u v : Ultrafilter ℕ+) :
    dilate k (u+v) = dilate k u + dilate k v :=
  uMap_add (fun x => k*x) (fun x y => mul_add k x y) u v

theorem pure_mul_eq_dilate (k : ℕ+) (u : Ultrafilter ℕ+) :
    (pure k : Ultrafilter ℕ+) * u = dilate k u := pure_mul_eq_map k u

/-- Every right translation into the dilation image can be reached after
    adding one principal ultrafilter, by a finite residue class argument. -/
theorem dilation_shift (k : ℕ+) (u : Ultrafilter ℕ+) :
    ∃ (t : ℕ+) (v : Ultrafilter ℕ+), dilate k v = (pure t : Ultrafilter ℕ+) + u := by
  have hres : ∀ᶠ (x : ℕ+) in (u : Filter ℕ+), ∃ b : Fin k.val, x.val % k.val = b.val :=
    Filter.Eventually.of_forall fun (x : ℕ+) => ⟨⟨x.val % k.val,Nat.mod_lt _ k.pos⟩,rfl⟩
  obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp hres
  let t : ℕ+ := ⟨k.val-b.val, by have := b.isLt; omega⟩
  let d : ℕ+ → ℕ+ := fun x => ⟨x.val / k.val + 1, Nat.succ_pos _⟩
  refine ⟨t,u.map d,?_⟩
  rw [pure_add_eq_map, dilate, Ultrafilter.map_map]
  apply Ultrafilter.coe_inj.mp
  simp only [Ultrafilter.coe_map]
  apply Filter.map_congr
  filter_upwards [hb] with x hx
  apply PNat.eq
  change k.val * (x.val/k.val+1) = (k.val-b.val)+x.val
  rw [Nat.mul_add, Nat.mul_one]
  have hd := Nat.mod_add_div x.val k.val
  have hlt := b.isLt
  omega

theorem dilation_preserves_minAddIdem (k : ℕ+) {p : Ultrafilter ℕ+}
    (hp : IsMinAddIdem p) : IsMinAddIdem (dilate k p) := by
  refine ⟨?_,?_⟩
  · rw [← dilate_add, hp.1]
  · intro u
    obtain ⟨t,v,hv⟩ := dilation_shift k u
    obtain ⟨r,hr⟩ := hp.2 v
    refine ⟨dilate k r + pure t,?_⟩
    calc
      _ = dilate k r + (((pure t : Ultrafilter ℕ+) + u) + dilate k p) := by
        rw [add_assoc, add_assoc]
      _ = dilate k r + (dilate k v + dilate k p) := by rw [hv]
      _ = dilate k (r+(v+p)) := by rw [dilate_add, dilate_add]
      _ = dilate k p := by rw [hr]

def AMI : Set (Ultrafilter ℕ+) := {p | IsMinAddIdem p ∧ Nonprincipal p}
def K : Set (Ultrafilter ℕ+) := closure AMI

theorem K_left_ideal (u p : Ultrafilter ℕ+) (hp : p ∈ K) : u*p ∈ K := by
  have hprincipal (k : ℕ+) : (pure k : Ultrafilter ℕ+)*p ∈ K := by
    rw [pure_mul_eq_dilate]
    have hm : Set.MapsTo (dilate k) AMI AMI := by
      intro r hr
      have hmin := dilation_preserves_minAddIdem k hr.1
      exact ⟨hmin,positive_add_idem_nonprincipal hmin.1⟩
    have hc : Continuous (dilate k) := continuous_uMap (fun x : ℕ+ => k*x)
    exact hm.closure hc hp
  have hclosed : IsClosed {r : Ultrafilter ℕ+ | r*p ∈ K} :=
    isClosed_closure.preimage (Ultrafilter.continuous_mul_left p)
  have hsub : range (pure : ℕ+ → Ultrafilter ℕ+) ⊆ {r : Ultrafilter ℕ+ | r*p ∈ K} := by
    rintro _ ⟨k,rfl⟩
    exact hprincipal k
  exact (closure_minimal hsub hclosed) (denseRange_pure u)

theorem K_nonprincipal {p : Ultrafilter ℕ+} (hp : p ∈ K) : Nonprincipal p :=
  closure_minimal (fun _ h => h.2) nonprincipal_closed hp

/-! ## Thick sets and the compact left ideal witnessing double centrality -/

def shifted (a : ℕ) (x : ℕ+) : ℕ+ := ⟨a+x.val, by have := x.pos; omega⟩

def AddThick (C : Set ℕ+) : Prop := ∀ L : ℕ, ∃ t : ℕ+, ∀ a ≤ L, shifted a t ∈ C

def W (C : Set ℕ+) (L : ℕ) : Set ℕ+ := {x | ∀ a ≤ L, shifted a x ∈ C}

theorem thick_contains_minAddIdem {C : Set ℕ+} (hC : AddThick C) :
    ∃ p : Ultrafilter ℕ+, C ∈ p ∧ IsMinAddIdem p := by
  let I : ℕ → Set (Ultrafilter ℕ+) := fun n => {p | W C n ∈ p}
  let J : Set (Ultrafilter ℕ+) := ⋂ n, I n
  have hclosed : ∀ n, IsClosed (I n) := fun n => ultrafilter_isClosed_basic _
  have hne : J.Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro n p hp
      exact mem_of_superset hp (fun _ hx a ha => hx a (by omega))
    · intro n
      obtain ⟨t,ht⟩ := hC n
      exact ⟨pure t,Ultrafilter.mem_pure.mpr ht⟩
    · exact (hclosed _).isCompact
    · exact hclosed
  have hleft : ∀ r p : Ultrafilter ℕ+, p ∈ J → r+p ∈ J := by
    intro r p hp
    change p ∈ ⋂ n, I n at hp
    change r+p ∈ ⋂ n, I n
    rw [mem_iInter] at hp ⊢
    intro n
    change ∀ᶠ x in ↑(r+p), x ∈ W C n
    rw [Ultrafilter.eventually_add]
    apply Filter.Eventually.of_forall
    intro a
    have hpa : W C (n+a.val) ∈ p := hp (n+a.val)
    filter_upwards [hpa] with b hb
    intro k hk
    have he : shifted k (a+b) = shifted (k+a.val) b := PNat.eq (by
      change k+(a.val+b.val)=(k+a.val)+b.val
      exact (Nat.add_assoc _ _ _).symm)
    rw [he]
    exact hb _ (by omega)
  obtain ⟨p,hp,hmin⟩ := minAddIdem_in_closed_left_ideal Ultrafilter.continuous_add_left
    J (isClosed_iInter hclosed) hne hleft
  refine ⟨p,?_,hmin⟩
  have h0 : W C 0 ∈ p := mem_iInter.mp hp 0
  apply mem_of_superset h0
  intro x hx
  have he : shifted 0 x = x := PNat.eq (Nat.zero_add _)
  simpa only [he] using hx 0 (Nat.le_refl _)

/-- Every width occurs with unbounded interval lengths, for its fixed prime. -/
def C (w : ℕ) : Set ℕ+ := {t | ∃ i, width i=w ∧ start i ≤ t.val ∧ t.val ≤ start i+len i}

theorem C_thick {w : ℕ} (hw : 0 < w) : AddThick (C w) := by
  intro L
  let i := Nat.pair (w-1) L
  have hwi : width i=w := by
    unfold width i
    rw [Nat.unpair_pair]
    omega
  have hli : len i=L+1 := by simp [len,i,Nat.unpair_pair]
  refine ⟨⟨start i,start_pos i⟩,?_⟩
  intro a ha
  exact ⟨i,hwi,by change start i ≤ a+start i; omega,
    by change a+start i ≤ start i+len i; omega⟩

/-- `A n` is the set of all bases of an initial multiplicative segment
    of length `n+1` lying in `S`. -/
def A (S : Set ℕ+) (n : ℕ) : Set ℕ+ := {t | ∀ a : ℕ+, a.val ≤ n+1 → a*t ∈ S}

theorem dilated_C_subset_A (n : ℕ) {t : ℕ+} (ht : t ∈ C (n+1)) :
    (Nat.toPNat (q (n+1)) (q_pos (n+1)))*t ∈ A E n := by
  obtain ⟨i,hwi,ht1,ht2⟩ := ht
  intro a ha
  apply mem_iUnion.mpr
  refine ⟨i,a.val,t.val,a.pos,by omega,ht1,ht2,?_⟩
  change a.val * (q (n+1)*t.val) = a.val * q (width i)*t.val
  rw [hwi, Nat.mul_assoc]

theorem A_contains_minAddIdem (n : ℕ) : ∃ p : Ultrafilter ℕ+, A E n ∈ p ∧ IsMinAddIdem p := by
  obtain ⟨p,hp,hmin⟩ := thick_contains_minAddIdem (C_thick (by omega : 0 < n+1))
  let k : ℕ+ := ⟨q (n+1),q_pos _⟩
  refine ⟨dilate k p,?_,dilation_preserves_minAddIdem k hmin⟩
  rw [dilate,Ultrafilter.mem_map]
  exact mem_of_superset hp (fun _ h => dilated_C_subset_A n h)

/-- The entire compact left ideal is inside the closure of the additive
    minimal idempotents. Its ultrafilters contain every initial-segment base set. -/
def J (S : Set ℕ+) : Set (Ultrafilter ℕ+) := ⋂ n : ℕ, K ∩ {p | A S n ∈ p}

theorem J_closed (S : Set ℕ+) : IsClosed (J S) := isClosed_iInter (fun n =>
    isClosed_closure.inter (ultrafilter_isClosed_basic (A S n)))

theorem J_nonempty {S : Set ℕ+}
    (h : ∀ n, ∃ p : Ultrafilter ℕ+, A S n ∈ p ∧ IsMinAddIdem p) : (J S).Nonempty := by
  unfold J
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n p hp
    refine ⟨hp.1,mem_of_superset hp.2 (fun _ ht a ha => ht a (by omega))⟩
  · intro n
    obtain ⟨p,hp,hmin⟩ := h n
    exact ⟨p,subset_closure ⟨hmin,positive_add_idem_nonprincipal hmin.1⟩,hp⟩
  · exact (isClosed_closure.inter (ultrafilter_isClosed_basic _)).isCompact
  · exact fun n => isClosed_closure.inter (ultrafilter_isClosed_basic (A S n))

theorem J_left_ideal {S : Set ℕ+} (r p : Ultrafilter ℕ+) (hp : p ∈ J S) : r*p ∈ J S := by
  rw [J,mem_iInter] at hp ⊢
  intro n
  refine ⟨K_left_ideal r p (hp 0).1,?_⟩
  change ∀ᶠ x in ↑(r*p), x ∈ A S n
  rw [Ultrafilter.eventually_mul]
  apply Filter.Eventually.of_forall
  intro a
  have hpa : A S ((n+1)*a.val) ∈ p := (hp _).2
  filter_upwards [hpa] with b hb
  intro c hc
  rw [← mul_assoc]
  exact hb (c*a) ((Nat.mul_le_mul_right a.val hc).trans (Nat.le_succ _))

/-- The paper's definition: membership in a multiplicative minimal
    idempotent in the closure of the additive minimal idempotents. -/
def DoublyCentral (S : Set ℕ+) : Prop :=
  ∃ p : Ultrafilter ℕ+, S ∈ p ∧ IsMinMulIdem p ∧ Nonprincipal p ∧ p ∈ closure AMI

/-- General sufficient criterion: additive centrality of all initial
    multiplicative segment base sets implies double centrality. -/
theorem doublyCentral_of_central_bases {S : Set ℕ+}
    (h : ∀ n, ∃ p : Ultrafilter ℕ+, A S n ∈ p ∧ IsMinAddIdem p) : DoublyCentral S := by
  obtain ⟨p,hp,hmin⟩ := minMulIdem_in_closed_left_ideal Ultrafilter.continuous_mul_left
    (J S) (J_closed S) (J_nonempty h) J_left_ideal
  have h0 := mem_iInter.mp hp 0
  refine ⟨p,?_,hmin,K_nonprincipal h0.1,h0.1⟩
  apply mem_of_superset h0.2
  intro t ht
  simpa only [one_mul] using ht 1 (by decide : (1 : ℕ+).val ≤ 0+1)

theorem E_doublyCentral : DoublyCentral E :=
  doublyCentral_of_central_bases A_contains_minAddIdem

/-- Full negation of Conjecture 6.5 on the positive integers. -/
theorem bergelson_moreira_conjecture_6_5_false :
    ∃ S : Set ℕ+, DoublyCentral S ∧ ∀ x y : ℕ+, ¬ (x+y ∈ S ∧ x*y ∈ S) :=
  ⟨E,E_doublyCentral,E_avoids_sum_product⟩

theorem not_conjecture_6_5 :
    ¬ ∀ S : Set ℕ+, DoublyCentral S → ∃ x y : ℕ+, x+y ∈ S ∧ x*y ∈ S := by
  intro h
  obtain ⟨x,y,hxy⟩ := h E E_doublyCentral
  exact E_avoids_sum_product x y hxy

/-! ## Transfer to the paper's integer-ring ultrafilter convention -/

@[to_additive principal_add_comm]
theorem principal_mul_comm {M : Type*} [CommSemigroup M] (a : M) (u : Ultrafilter M) :
    (pure a : Ultrafilter M)*u = u*(pure a : Ultrafilter M) := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro P
  simp only [Ultrafilter.eventually_mul,Ultrafilter.coe_pure,Filter.eventually_pure,mul_comm a]

theorem closed_mem_of_principal {M X : Type*} [TopologicalSpace X]
    (f : Ultrafilter M → X) (hf : Continuous f) (S : Set X) (hS : IsClosed S)
    (h : ∀ a : M, f (pure a) ∈ S) (p : Ultrafilter M) : f p ∈ S := by
  have hsub : range (pure : M → Ultrafilter M) ⊆ f ⁻¹' S := by
    rintro _ ⟨a,rfl⟩
    exact h a
  exact closure_minimal hsub (hS.preimage hf) (denseRange_pure p)

/- The original paper phrases minimality in terms of the compact dynamical
   system of principal translations. Closed invariant sets are left ideals
   by density and right continuity. We prove the precise equivalence. -/
@[to_additive closed_principal_add_invariant]
theorem closed_principal_mul_invariant {M : Type*} [Semigroup M]
    {L : Set (Ultrafilter M)} (hc : IsClosed L)
    (h : ∀ (a : M) (p : Ultrafilter M), p ∈ L → (pure a : Ultrafilter M)*p ∈ L)
    (u p : Ultrafilter M) (hp : p ∈ L) : u*p ∈ L :=
  closed_mem_of_principal (·*p) (Ultrafilter.continuous_mul_left p) L hc
    (fun a => h a p hp) u

@[to_additive IsMinAddInvariant]
def IsMinMulInvariant {M : Type*} [Semigroup M] (L : Set (Ultrafilter M)) : Prop :=
  IsCompact L ∧ L.Nonempty ∧
    (∀ (a : M) (p : Ultrafilter M), p ∈ L → (pure a : Ultrafilter M)*p ∈ L) ∧
    ∀ V : Set (Ultrafilter M), IsCompact V → V.Nonempty →
      (∀ (a : M) (p : Ultrafilter M), p ∈ V → (pure a : Ultrafilter M)*p ∈ V) →
      V ⊆ L → L ⊆ V

@[to_additive minAddIdem_iff_minAddInvariant]
theorem minMulIdem_iff_minMulInvariant {M : Type*} [Semigroup M] (p : Ultrafilter M) :
    IsMinMulIdem p ↔ p*p=p ∧ ∃ L, IsMinMulInvariant L ∧ p ∈ L := by
  constructor
  · intro hp
    obtain ⟨hi,L,hL,hpL⟩ := (minMulIdem_iff_minMulLeftIdeal p).mp hp
    have hsub : range (·*p) ⊆ L := by
      rintro _ ⟨q,rfl⟩
      exact hL.1.2 q p hpL
    have hleft : IsMulLeftIdeal (range (·*p)) := by
      refine ⟨⟨p,⟨p,hi⟩⟩,?_⟩
      rintro a _ ⟨b,rfl⟩
      exact ⟨a*b,mul_assoc _ _ _⟩
    have he : range (·*p) = L := le_antisymm hsub (hL.2 _ hleft hsub)
    refine ⟨hi,L,⟨?_,hL.1.1,fun a x hx => hL.1.2 (pure a) x hx,?_⟩,hpL⟩
    · rw [← he]
      exact isCompact_range (Ultrafilter.continuous_mul_left p)
    · intro V hvc hvn hvi hvs
      exact hL.2 V ⟨hvn,closed_principal_mul_invariant hvc.isClosed hvi⟩ hvs
  · rintro ⟨hi,L,hL,hpL⟩
    refine ⟨hi,?_⟩
    intro q
    have hleft := closed_principal_mul_invariant hL.1.isClosed hL.2.2.1
    have hqp := hleft q p hpL
    have hs : range (·*(q*p)) ⊆ L := by
      rintro _ ⟨r,rfl⟩
      exact hleft r _ hqp
    have hinv : ∀ (a : M) (v : Ultrafilter M), v ∈ range (·*(q*p)) →
        (pure a : Ultrafilter M)*v ∈ range (·*(q*p)) := by
      rintro a _ ⟨r,rfl⟩
      exact ⟨pure a*r,mul_assoc _ _ _⟩
    exact hL.2.2.2 _ (isCompact_range (Ultrafilter.continuous_mul_left (q*p)))
      ⟨_,⟨p,rfl⟩⟩ hinv hs hpL

/-- The embedding of positive natural numbers in the additive integers. -/
def intEmbed (a : ℕ+) : ℤ := (a.val : ℤ)

theorem intEmbed_injective : Function.Injective intEmbed := fun _ _ h =>
  PNat.eq (Int.natCast_inj.mp h)

theorem intEmbed_add (a b : ℕ+) : intEmbed (a+b)=intEmbed a+intEmbed b := by
  simp only [intEmbed,PNat.add_coe,Nat.cast_add]

theorem intEmbed_preserves_minAddIdem {p : Ultrafilter ℕ+} (hp : IsMinAddIdem p) :
    IsMinAddIdem (p.map intEmbed) := by
  let P := p.map intEmbed
  let f : Ultrafilter ℕ+ → Ultrafilter ℤ := fun r => (r+p).map intEmbed
  have hf (r : Ultrafilter ℕ+) : f r = r.map intEmbed + P :=
    uMap_add intEmbed intEmbed_add r p
  have hclosed : IsClosed (range f) :=
    (isCompact_range ((continuous_uMap intEmbed).comp (Ultrafilter.continuous_add_left p))).isClosed
  refine ⟨?_,?_⟩
  · change P+P=P
    dsimp only [P]
    rw [← uMap_add intEmbed intEmbed_add p p,hp.1]
  · intro q
    have hprincipal (z : ℤ) : (pure z : Ultrafilter ℤ)+P ∈ range f := by
      let t : ℕ+ := Nat.toPNat ((-z).toNat+1) (Nat.succ_pos _)
      have hzt : 0 < z + intEmbed t := by
        change 0 < z + (((-z).toNat+1 : ℕ) : ℤ)
        omega
      let c : ℕ+ := Nat.toPNat (z+intEmbed t).toNat (by omega)
      have hc : intEmbed c = z + intEmbed t := by
        change ((z+intEmbed t).toNat : ℤ) = z+intEmbed t
        omega
      obtain ⟨r,hr⟩ := hp.2 (pure t)
      have he : (pure t : Ultrafilter ℕ+)+(r+p)=p := by
        calc
          _ = ((pure t : Ultrafilter ℕ+)+r)+p := (add_assoc _ _ _).symm
          _ = (r+(pure t : Ultrafilter ℕ+))+p := by rw [principal_add_comm t r]
          _ = p := (add_assoc _ _ _).trans hr
      refine ⟨pure c+r,?_⟩
      calc
        f ((pure c : Ultrafilter ℕ+)+r) = (pure (intEmbed c) : Ultrafilter ℤ)+(r+p).map intEmbed := by
          change (((pure c : Ultrafilter ℕ+)+r)+p).map intEmbed = _
          rw [add_assoc,uMap_add intEmbed intEmbed_add,Ultrafilter.map_pure]
        _ = ((pure z : Ultrafilter ℤ)+pure (intEmbed t))+(r+p).map intEmbed := by
          rw [hc,pure_add]
        _ = (pure z : Ultrafilter ℤ)+(((pure t : Ultrafilter ℕ+)+(r+p)).map intEmbed) := by
          rw [uMap_add intEmbed intEmbed_add (pure t) (r+p),Ultrafilter.map_pure,add_assoc]
        _ = (pure z : Ultrafilter ℤ)+P := by rw [he]
    obtain ⟨a,ha⟩ := closed_mem_of_principal (·+P) (Ultrafilter.continuous_add_left P)
      (range f) hclosed hprincipal q
    obtain ⟨r,hr⟩ := hp.2 a
    refine ⟨r.map intEmbed,?_⟩
    change r.map intEmbed+(q+P)=P
    rw [← ha]
    change r.map intEmbed+(a+p).map intEmbed=p.map intEmbed
    rw [← uMap_add intEmbed intEmbed_add,hr]

/-- The multiplicative semigroup of nonzero integers. -/
def Znonzero : Submonoid ℤ where
  carrier := {z | z ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := fun ha hb => mul_ne_zero ha hb

def nzEmbed (a : ℕ+) : Znonzero := ⟨intEmbed a,by
  change (a.val : ℤ) ≠ 0
  exact_mod_cast a.pos.ne'⟩

theorem nzEmbed_injective : Function.Injective nzEmbed := fun _ _ h =>
  intEmbed_injective (congrArg Subtype.val h)

theorem nzEmbed_mul (a b : ℕ+) : nzEmbed (a*b)=nzEmbed a*nzEmbed b := by
  apply Subtype.ext
  change ((a.val*b.val : ℕ) : ℤ) = (a.val : ℤ)*(b.val : ℤ)
  exact Nat.cast_mul _ _

def negSign : Znonzero := ⟨-1,by norm_num [Znonzero]⟩

theorem negSign_sq : negSign*negSign=1 := by
  apply Subtype.ext
  change (-1 : ℤ)*(-1)=1
  norm_num

theorem nz_sign_cases (z : Znonzero) : ∃ a : ℕ+, z=nzEmbed a ∨ z=negSign*nzEmbed a := by
  have hz : z.val ≠ 0 := z.prop
  by_cases h : 0 < z.val
  · let a : ℕ+ := Nat.toPNat z.val.toNat (by omega)
    refine ⟨a,Or.inl ?_⟩
    apply Subtype.ext
    change z.val = (z.val.toNat : ℤ)
    omega
  · let a : ℕ+ := Nat.toPNat (-z.val).toNat (by omega)
    refine ⟨a,Or.inr ?_⟩
    apply Subtype.ext
    change z.val = (-1 : ℤ)*(((-z.val).toNat : ℕ) : ℤ)
    omega

theorem pure_one_mul {M : Type*} [Monoid M] (u : Ultrafilter M) :
    (pure (1 : M) : Ultrafilter M)*u=u := by
  rw [pure_mul_eq_map]
  simp

theorem nzEmbed_preserves_minMulIdem {p : Ultrafilter ℕ+} (hp : IsMinMulIdem p) :
    IsMinMulIdem (p.map nzEmbed) := by
  let P := p.map nzEmbed
  let f : Ultrafilter ℕ+ → Ultrafilter Znonzero := fun r => (r*p).map nzEmbed
  let neg : Ultrafilter Znonzero := pure negSign
  have hf (r : Ultrafilter ℕ+) : f r = r.map nzEmbed * P :=
    uMap_mul nzEmbed nzEmbed_mul r p
  let g : Ultrafilter ℕ+ → Ultrafilter Znonzero := fun r => neg*f r
  have cf : Continuous f := (continuous_uMap nzEmbed).comp (Ultrafilter.continuous_mul_left p)
  have cg : Continuous g := by
    change Continuous (fun r => (pure negSign : Ultrafilter Znonzero)*f r)
    simp only [pure_mul_eq_map]
    exact (continuous_uMap (fun a : Znonzero => negSign*a)).comp cf
  let D := range f ∪ range g
  have hclosed : IsClosed D := (isCompact_range cf).isClosed.union (isCompact_range cg).isClosed
  have hneg : neg*neg = pure (1 : Znonzero) := by
    change (pure negSign : Ultrafilter Znonzero)*pure negSign=pure (1 : Znonzero)
    rw [pure_mul,negSign_sq]
  refine ⟨?_,?_⟩
  · change P*P=P
    dsimp only [P]
    rw [← uMap_mul nzEmbed nzEmbed_mul p p,hp.1]
  · intro q
    have hprincipal (z : Znonzero) : (pure z : Ultrafilter Znonzero)*P ∈ D := by
      obtain ⟨a,ha | ha⟩ := nz_sign_cases z
      · apply Or.inl
        refine ⟨pure a,?_⟩
        rw [hf,Ultrafilter.map_pure,ha]
      · apply Or.inr
        refine ⟨pure a,?_⟩
        change neg*f (pure a)=(pure z : Ultrafilter Znonzero)*P
        rw [hf,Ultrafilter.map_pure,ha,← pure_mul,mul_assoc]
    have hq := closed_mem_of_principal (·*P) (Ultrafilter.continuous_mul_left P)
      D hclosed hprincipal q
    rcases hq with ⟨a,ha⟩ | ⟨a,ha⟩
    · obtain ⟨r,hr⟩ := hp.2 a
      refine ⟨r.map nzEmbed,?_⟩
      change r.map nzEmbed*(q*P)=P
      rw [← ha]
      change r.map nzEmbed*(a*p).map nzEmbed=p.map nzEmbed
      rw [← uMap_mul nzEmbed nzEmbed_mul,hr]
    · obtain ⟨r,hr⟩ := hp.2 a
      refine ⟨r.map nzEmbed*neg,?_⟩
      change (r.map nzEmbed*neg)*(q*P)=P
      rw [← ha]
      change (r.map nzEmbed*neg)*(neg*f a)=P
      calc
        _ = r.map nzEmbed*((neg*neg)*f a) := by rw [mul_assoc,mul_assoc neg]
        _ = r.map nzEmbed*f a := by rw [hneg,pure_one_mul]
        _ = p.map nzEmbed := by
          change r.map nzEmbed*(a*p).map nzEmbed=p.map nzEmbed
          rw [← uMap_mul nzEmbed nzEmbed_mul,hr]

def AMI_Z : Set (Ultrafilter ℤ) := {p | IsMinAddIdem p ∧ Nonprincipal p}

/-- Ring convention: multiply on β(ℤ\{0}), add on βℤ, and use
    the natural continuous embedding of the former into the latter. -/
def DoublyCentralZ (S : Set ℤ) : Prop :=
    ∃ p : Ultrafilter Znonzero, (Subtype.val ⁻¹' S : Set Znonzero) ∈ p ∧
      IsMinMulIdem p ∧ Nonprincipal p ∧ p.map Subtype.val ∈ closure AMI_Z

theorem doublyCentral_transfer {S : Set ℕ+} (h : DoublyCentral S) :
    DoublyCentralZ (intEmbed '' S) := by
  obtain ⟨p,hp,hmin,hnp,hcl⟩ := h
  refine ⟨p.map nzEmbed,?_,nzEmbed_preserves_minMulIdem hmin,
    nonprincipal_map nzEmbed_injective hnp,?_⟩
  · rw [Ultrafilter.mem_map]
    exact mem_of_superset hp (fun x hx => ⟨x,hx,rfl⟩)
  · rw [Ultrafilter.map_map]
    change p.map intEmbed ∈ closure AMI_Z
    have hm : Set.MapsTo (Ultrafilter.map intEmbed) AMI AMI_Z :=
      fun _ hp => ⟨intEmbed_preserves_minAddIdem hp.1,nonprincipal_map intEmbed_injective hp.2⟩
    exact hm.closure (continuous_uMap intEmbed) hcl

theorem E_Z_avoids_sum_product (x y : ℤ) : ¬ (x+y ∈ intEmbed '' E ∧ x*y ∈ intEmbed '' E) := by
  rintro ⟨⟨s,hs,hs'⟩,⟨v,hv,hv'⟩⟩
  have hspos : 0 < x+y := by rw [← hs']; change 0<(s.val:ℤ); exact_mod_cast s.pos
  have hvpos : 0 < x*y := by rw [← hv']; change 0<(v.val:ℤ); exact_mod_cast v.pos
  have hxhy : 0 < x ∧ 0 < y := by
    rcases (mul_pos_iff.mp hvpos) with h | h
    · exact h
    · omega
  let a : ℕ+ := Nat.toPNat x.toNat (by omega)
  let b : ℕ+ := Nat.toPNat y.toNat (by omega)
  have ha : intEmbed a=x := by change (x.toNat : ℤ)=x; omega
  have hb : intEmbed b=y := by change (y.toNat : ℤ)=y; omega
  have has : a+b=s := by
    have h : intEmbed (a+b)=intEmbed s := by rw [intEmbed_add,ha,hb,hs']
    change ((a+b).val : ℤ) = (s.val : ℤ) at h
    exact PNat.eq (Int.natCast_inj.mp h)
  have hbv : a*b=v := by
    have h : intEmbed (a*b)=intEmbed v := by
      change (((a.val*b.val : ℕ) : ℤ))=intEmbed v
      rw [Nat.cast_mul]
      change intEmbed a*intEmbed b = intEmbed v
      rw [ha,hb,hv']
    change ((a*b).val : ℤ) = (v.val : ℤ) at h
    exact PNat.eq (Int.natCast_inj.mp h)
  exact E_avoids_sum_product a b ⟨has ▸ hs,hbv ▸ hv⟩

theorem bergelson_moreira_conjecture_6_5_ring_false :
    ∃ S : Set ℤ, (∀ z ∈ S, 0 < z) ∧ DoublyCentralZ S ∧
      ∀ x y : ℤ, ¬ (x+y ∈ S ∧ x*y ∈ S) := by
  refine ⟨intEmbed '' E,?_,doublyCentral_transfer E_doublyCentral,E_Z_avoids_sum_product⟩
  rintro _ ⟨a,_,rfl⟩
  change 0 < (a.val : ℤ)
  exact_mod_cast a.pos

/-- The additive minimal idempotents expressed literally using minimal
    nonempty compact invariant sets of the principal-translation action. -/
def PublishedAMI_Z : Set (Ultrafilter ℤ) := {p | Nonprincipal p ∧ p+p=p ∧
  ∃ L, IsMinAddInvariant L ∧ p ∈ L}

theorem publishedAMI_Z_eq : PublishedAMI_Z = AMI_Z := by
  ext p
  change (Nonprincipal p ∧ p+p=p ∧ ∃ L, IsMinAddInvariant L ∧ p ∈ L) ↔
    (IsMinAddIdem p ∧ Nonprincipal p)
  rw [← minAddIdem_iff_minAddInvariant]
  exact and_comm

/-- DC in Definition 3.5 of the paper, with minimality in Definition 3.4
    in terms of the two compact principal-translation dynamical systems. -/
def PublishedDC (S : Set ℤ) : Prop :=
  ∃ p : Ultrafilter Znonzero, (Subtype.val ⁻¹' S : Set Znonzero) ∈ p ∧
    Nonprincipal p ∧ p*p=p ∧ (∃ L, IsMinMulInvariant L ∧ p ∈ L) ∧
    p.map Subtype.val ∈ closure PublishedAMI_Z

theorem publishedDC_iff (S : Set ℤ) : PublishedDC S ↔ DoublyCentralZ S := by
  rw [PublishedDC,DoublyCentralZ,publishedAMI_Z_eq]
  constructor
  · rintro ⟨p,hp,hn,hi,⟨L,hL,hm⟩,hc⟩
    exact ⟨p,hp,(minMulIdem_iff_minMulInvariant p).mpr ⟨hi,L,hL,hm⟩,hn,hc⟩
  · rintro ⟨p,hp,hm,hn,hc⟩
    obtain ⟨hi,L,hL,hpL⟩ := (minMulIdem_iff_minMulInvariant p).mp hm
    exact ⟨p,hp,hn,hi,⟨L,hL,hpL⟩,hc⟩

/-- The disproof in the original published ring convention, even with no
    restrictions on the integer inputs in the forbidden configuration. -/
theorem published_conjecture_6_5_false :
    ∃ S : Set ℤ, (∀ z ∈ S, 0 < z) ∧ PublishedDC S ∧
      ∀ x y : ℤ, ¬ (x+y ∈ S ∧ x*y ∈ S) := by
  obtain ⟨S,hpos,hDC,havoid⟩ := bergelson_moreira_conjecture_6_5_ring_false
  exact ⟨S,hpos,(publishedDC_iff S).mpr hDC,havoid⟩

theorem not_published_conjecture_6_5 :
    ¬ ∀ S : Set ℤ, (∀ z ∈ S, 0 < z) → PublishedDC S →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x+y ∈ S ∧ x*y ∈ S := by
  intro h
  obtain ⟨S,hpos,hDC,havoid⟩ := published_conjecture_6_5_false
  obtain ⟨x,y,_,_,hs,hp⟩ := h S hpos hDC
  exact havoid x y ⟨hs,hp⟩

#print axioms bergelson_moreira_conjecture_6_5_false
#print axioms not_conjecture_6_5
#print axioms bergelson_moreira_conjecture_6_5_ring_false
#print axioms published_conjecture_6_5_false
#print axioms not_published_conjecture_6_5

end DCSetCounterexample

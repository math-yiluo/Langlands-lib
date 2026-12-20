import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPowerMultiplicity
import Langlands.Covering.KazhdanPatterson.KPTraceScalarOrbits

noncomputable section
open Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.TraceFormula Langlands.JacquetLanglands
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
variable {F : Type} [Field F]
local notation "P" => RegularSplitPair F
local notation "D" => ConjClasses (RationalGL F 2)
local notation "δ" => diagonalMatrixUnits (n := Fin 2) F
local notation "X" => RationalGL F 2
variable (n : ℕ)

/-- A conjugacy class represented by a regular elliptic power. -/
def IsRegularEllipticPower (c : D) : Prop :=
  ∃ x : X, IsRegularElliptic (x ^ n) ∧ ConjClasses.mk (x ^ n) = c

variable {n}

theorem isRegularEllipticPower_iff (x : X) :
    IsRegularEllipticPower n (kpTraceClassPower n (ConjClasses.mk x)) ↔
      IsRegularElliptic (x ^ n) := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  obtain ⟨u,hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (show ConjClasses.mk (x ^ n) = ConjClasses.mk (y ^ n) from he.symm))
  have h := isRegularElliptic_conj_iff u⁻¹ (x ^ n)
  rw [inv_inv,hu] at h
  exact h.mp hy

private theorem diagonal_not_elliptic (s : P) : ¬ IsRegularElliptic (δ s.val ^ n) := by
  intro h
  have hi := h.2
  rw [← map_pow, diagonalMatrixUnits_val, Matrix.charpoly_diagonal, Fin.prod_univ_two] at hi
  exact (hi.isUnit_or_isUnit rfl).elim (Polynomial.not_isUnit_X_sub_C _)
    (Polynomial.not_isUnit_X_sub_C _)

theorem IsRegularEllipticPower.not_split_root {d : D}
    (h : IsRegularEllipticPower n (kpTraceClassPower n d)) : d ∉ Set.range splitPairClass := by
  rintro ⟨s,rfl⟩
  exact diagonal_not_elliptic s ((isRegularEllipticPower_iff (δ s.val)).mp h)

theorem IsRegularEllipticPower.not_split {c : D} (h : IsRegularEllipticPower n c) :
    ¬ IsRegularSplitPower n c := by
  rintro ⟨s,_,rfl⟩
  exact diagonal_not_elliptic s ((isRegularEllipticPower_iff (δ s.val)).mp h)

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
local notation "R" => kpTraceClassPower (K := F) (r := 2) n

include hζ in
private theorem ncard_elliptic_power {c : D} (hc : IsRegularEllipticPower n c) :
    ((R) ⁻¹' {c}).ncard = n := by
  have he : (R) ⁻¹' {c} = {d : D | ∃ x : X, ConjClasses.mk x = d ∧ ConjClasses.mk (x ^ n) = c} := by
    ext d
    change (R) d = c ↔ ∃ x : X, ConjClasses.mk x = d ∧ ConjClasses.mk (x ^ n) = c
    obtain ⟨x,rfl⟩ := ConjClasses.exists_rep d
    refine ⟨fun h => ⟨x,rfl,h⟩,?_⟩
    rintro ⟨y,hy,hy'⟩
    exact (congrArg (R) hy).symm.trans hy'
  rw [he, ← Nat.card_coe_set_eq]
  exact kpTracePowerClasses.card_roots hζ (⟨c,hc⟩ : kpTracePowerClasses F n 2)

/-- Root classes of a regular elliptic power, empty off that locus. -/
def ellipticPowerFibre (c : D) : Finset D :=
  if hc : IsRegularEllipticPower n c then
    (Set.finite_of_ncard_ne_zero ((ncard_elliptic_power hζ hc).symm ▸ NeZero.ne n :
      ((R) ⁻¹' {c}).ncard ≠ 0)).toFinset
  else ∅

theorem mem_ellipticPowerFibre {c d : D} :
    d ∈ ellipticPowerFibre hζ c ↔ IsRegularEllipticPower n c ∧ (R) d = c := by
  by_cases hc : IsRegularEllipticPower n c
  · rw [ellipticPowerFibre, dite_eq_left hc, Set.Finite.mem_toFinset, and_iff_right hc]
    rfl
  · simp [ellipticPowerFibre,hc]

theorem card_ellipticPowerFibre {c : D} (hc : IsRegularEllipticPower n c) :
    (ellipticPowerFibre hζ c).card = n := by
  rw [ellipticPowerFibre, dite_eq_left hc, ← Set.ncard_eq_toFinset_card _ _, ncard_elliptic_power hζ hc]

/-- The root classes of all regular elliptic powers in a finite set. -/
def ellipticRootsOver (S : Finset D) : Finset D := S.biUnion (ellipticPowerFibre hζ)

theorem mem_ellipticRootsOver {d : D} {S : Finset D} :
    d ∈ ellipticRootsOver hζ S ↔ IsRegularEllipticPower n ((R) d) ∧ (R) d ∈ S := by
  simp only [ellipticRootsOver, Finset.mem_biUnion, mem_ellipticPowerFibre]
  exact ⟨fun ⟨c,h,hc,he⟩ => he.symm ▸ And.intro hc h,fun ⟨hi,h⟩ => ⟨_,h,hi,rfl⟩⟩

theorem sum_ellipticRootsOver (S : Finset D) (f : D → ℂ) :
    (∑ d ∈ ellipticRootsOver hζ S, f ((R) d)) =
      n * ∑ c ∈ S with IsRegularEllipticPower n c, f c := by
  have hd : Set.PairwiseDisjoint (↑S : Set D) (ellipticPowerFibre hζ) := by
    intro c _ d _ h
    exact Finset.disjoint_left.mpr fun _ hc hd => h ((((mem_ellipticPowerFibre hζ).mp hc).2.symm).trans
      ((mem_ellipticPowerFibre hζ).mp hd).2)
  rw [ellipticRootsOver, Finset.sum_biUnion hd, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : IsRegularEllipticPower n c
  · rw [ite_eq_left hc, Finset.sum_congr (s₁ := ellipticPowerFibre hζ c) rfl
      (fun d hd => congrArg f ((mem_ellipticPowerFibre hζ).mp hd).2), Finset.sum_const,
      card_ellipticPowerFibre hζ hc, nsmul_eq_mul]
  · rw [ite_eq_right hc, ellipticPowerFibre, dite_eq_right hc, Finset.sum_empty, mul_zero]

end Langlands.KazhdanPatterson.RankTwoMoments

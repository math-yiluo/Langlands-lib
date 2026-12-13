import Langlands.Representation.RealReductive.CartanChamberBoundaryBound
import Langlands.Representation.Archimedean.HarishChandraComplexAdjointBasis
import Langlands.Representation.Archimedean.HarishChandraRegularSetHaar

/-! # Opposite Cartan factors and the shifted adjoint coefficient -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold Module Filter Polynomial
open scoped Classical Topology ContDiff Manifold TensorProduct

namespace Langlands.Algebra.HarishChandra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    {X : H} (B : SortedWeightBasis H X)

theorem IsRealRegular.neg (hX : IsRealRegular H X) : IsRealRegular H (-X) := by
  intro χ hn hw
  change (weightForm hw (-X)).re ≠ 0
  rw [map_neg, Complex.neg_re]
  exact neg_ne_zero.mpr (hX χ hn hw)

namespace SortedWeightBasis

private theorem weight_neg (i : Fin B.n) : (B.w i (-X)).re = -realWeight B.w X i := by
  let w := weightForm (weightSpace_ne_bot_of_mem (B.mem i) (B.b.ne_zero i))
  change (w (-X)).re = -(w X).re
  rw [map_neg, Complex.neg_re]

/-- Reverse the basis to sort its weights at the opposite regular element. -/
abbrev reversed : SortedWeightBasis H (-X) where
  n := B.n
  b := B.b.reindex Fin.revPerm
  w i := B.w i.rev
  mem i := by simpa using B.mem i.rev
  antitone := by
    intro i j hij
    change (B.w j.rev (-X)).re ≤ (B.w i.rev (-X)).re
    rw [B.weight_neg, B.weight_neg]
    exact neg_le_neg (B.antitone (Fin.rev_le_rev.mpr hij))
  zero := by
    intro i hi
    change (B.w i.rev (-X)).re = 0 at hi
    rw [B.weight_neg, neg_eq_zero] at hi
    simpa using B.zero _ hi
  line i j hn he := Fin.rev_injective (B.line _ _ hn he)

@[simp] theorem reversed_b (i : Fin B.n) : B.reversed.b i = B.b i.rev := by
  exact B.b.reindex_apply Fin.revPerm i

theorem prod_nonzero_eq_opposite (p : Fin B.n → ℂ) :
    (∏ i ∈ Finset.univ.filter (fun i => realWeight B.w X i ≠ 0), p i) =
      (∏ i : B.NegativeLetterIndex, p i) *
        (∏ i : B.reversed.NegativeLetterIndex, p (Fin.rev i.val)) := by
  let q := realWeight B.w X
  have hn : (∏ i : B.NegativeLetterIndex, p i) =
      ∏ i ∈ Finset.univ.filter (fun i => q i < 0), p i :=
    (Finset.prod_subtype _ (fun i => by simp [q]) p).symm
  have hp : (∏ i : B.reversed.NegativeLetterIndex, p (Fin.rev i.val)) =
      ∏ i ∈ Finset.univ.filter (fun i => 0 < q i), p i := by
    have he (i : Fin B.n) : realWeight B.reversed.w (-X) i < 0 ↔ 0 < q i.rev := by
      change (B.w i.rev (-X)).re < 0 ↔ _
      rw [B.weight_neg, neg_lt_zero]
    rw [← Finset.prod_subtype (Finset.univ.filter (fun i : Fin B.n => 0 < q i.rev))
      (p := fun i => realWeight B.reversed.w (-X) i < 0) (fun i => by simp [he])
      (fun i => p i.rev), Finset.prod_filter, Finset.prod_filter]
    exact Fintype.prod_equiv Fin.revPerm _ _ fun i => rfl
  rw [hn, hp, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases lt_trichotomy (q i) 0 with h | h | h
  · simp [← show q = realWeight B.w X from rfl, h, h.ne, not_lt.mpr h.le]
  · simp [← show q = realWeight B.w X from rfl, h]
  · simp [← show q = realWeight B.w X from rfl, h, h.ne', not_lt.mpr h.le]

theorem card_zero_eq_finrank (hC : IsSplitCartan H) :
    (Finset.univ.filter fun i => realWeight B.w X i = 0).card = finrank ℂ H := by
  let s := Finset.univ.filter fun i => realWeight B.w X i = 0
  have hspan : Submodule.span ℂ (B.b '' (s : Set (Fin B.n))) = H.toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      exact (B.zero i (Finset.mem_filter.mp hi).2).1
    · intro v hv
      rw [B.b.mem_span_image]
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B.realWeight_eq_zero_iff i).mpr ?_⟩
      exact by_contra fun hn => Finsupp.mem_support_iff.mp hi
        (B.repr_eq_zero_of_mem hC.isLieAbelian hv i hn)
  let b : s → L := fun i => B.b i.val
  have hb : LinearIndependent ℂ b := B.b.linearIndependent.comp _ Subtype.val_injective
  have hr : Set.range b = B.b '' (s : Set (Fin B.n)) := by
    change Set.range (B.b ∘ Subtype.val) = _
    rw [Set.range_comp, Subtype.range_coe]
  have hd := finrank_span_eq_card hb
  rw [hr, hspan, Fintype.card_coe] at hd
  exact hd.symm

end SortedWeightBasis
end Langlands.Algebra.HarishChandra

namespace Langlands.Archimedean

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤ℂ)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {H : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)}
  {X : H} (B : SortedWeightBasis H X)

/-- The shifted adjoint coefficient for a diagonal action fixing the Cartan. -/
theorem shiftedAdjointCharpoly_coeff_sortedWeightBasis (hC : IsSplitCartan H)
    (g : G) (a : Fin B.n → ℂ) (hH : ∀ h : H, complexGroupAdjoint I g (h : 𝔤ℂ) = h)
    (hAd : ∀ i, complexGroupAdjoint I g (B.b i) = a i • B.b i) :
    ((shiftedAdjointCharpoly I g).coeff (finrank ℂ H) : ℂ) =
      ∏ i ∈ Finset.univ.filter (fun i => realWeight B.w X i ≠ 0), (1 - a i) := by
  have hmat : complexAdjointMatrixInBasis I B.b g = Matrix.diagonal a := by
    ext i j
    rw [complexAdjointMatrixInBasis_apply, LinearMap.toMatrix_apply, hAd]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  let s := Finset.univ.filter fun i => realWeight B.w X i = 0
  let q (i : Fin B.n) := (Polynomial.X : ℂ[X]) - Polynomial.C (a i - 1)
  have hq : (∏ i ∈ s, q i) = (Polynomial.X : ℂ[X]) ^ s.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have heq : a i = 1 := smul_left_injective ℂ (B.b.ne_zero i)
      ((hAd i).symm.trans ((hH ⟨_, (B.zero i (Finset.mem_filter.mp hi).2).1⟩).trans
        (one_smul ℂ (B.b i)).symm))
    simp [q, heq]
  rw [← coeff_charpoly_complexAdjointMatrixInBasis_sub_one I B.b, hmat,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.charpoly_diagonal,
    ← B.card_zero_eq_finrank hC]
  change (∏ i, q i).coeff s.card = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => realWeight B.w X i = 0) q,
    hq, coeff_X_pow_mul']
  simp only [le_rfl, ite_true, Nat.sub_self]
  rw [← constantCoeff_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [q]

variable [T2Space G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "J" => 𝓘(ℝ, F)
local notation "Fℂ" => ℂ ⊗[ℝ] F

set_option maxHeartbeats 1600000 in
/-- Bound the Weyl numerator on a translated slice in diagonal coordinates by
applying the chamber estimate to both orderings. -/
theorem exists_bound_shiftedAdjoint_cartanSlice
    (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (hrank : ∀ g : G, IsHarishChandraRegular I g → adjointGeneralizedFixedDimension I g = finrank ℂ H)
    (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (e : Fℂ ≃ₗ[ℂ] H)
    (he : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ))
    (b : G) (a : Fin B.n → ℂ) (ha : ∀ i, a i ≠ 0)
    (hAdH : ∀ x, ∀ h : H, complexGroupAdjoint I (b * χ x) (h : 𝔤ℂ) = h)
    (hAd : ∀ x, ∀ i, complexGroupAdjoint I (b * χ x) (B.b i) =
      cartanSliceTwist B e a x i • B.b i)
    {ξ : Z → ℂ} {Θ : G → ℂ} (hΘ : HasRegularEigenfunctionGerms Θ ξ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 (0 : F), IsHarishChandraRegular I (b * χ x) →
      Real.sqrt |(shiftedAdjointCharpoly I (b * χ x)).coeff
        (adjointGeneralizedFixedDimension I (b * χ x))| * ‖Θ (b * χ x)‖ ≤ M := by
  by_cases hn : ∃ g : G, IsHarishChandraRegular I g
  case neg => exact ⟨0, le_rfl, Eventually.of_forall fun _ h => (hn ⟨_, h⟩).elim⟩
  obtain ⟨g, hg⟩ := hn
  have hcoeff (x) := shiftedAdjointCharpoly_coeff_sortedWeightBasis B hC _ _ (hAdH x) (hAd x)
  have hreg (x) : IsHarishChandraRegular I (b * χ x) ↔
      ∀ i, cartanSliceTwist B e a x i = 1 → realWeight B.w X i = 0 := by
    rw [← shiftedAdjointCharpoly_coeff_ne_zero_iff_of_regular I hg, hrank g hg,
      ← Complex.ofReal_ne_zero, hcoeff, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero]
    exact ⟨fun h i hi => by_contra fun hne => h i hne hi.symm,
      fun h i hne hi => hne (h i hi.symm)⟩
  obtain ⟨C⟩ := hC.nonempty_weightBasis
  obtain ⟨M, hM, hm⟩ := exists_bound_cartanChamberProduct B hC hX C χ hχ h₀ hadd e he b a ha
    hAdH hAd hreg hΘ
  let a' (i : Fin B.n) := a i.rev
  have hAd' (x) (i : Fin B.n) : complexGroupAdjoint I (b * χ x) (B.reversed.b i) =
      cartanSliceTwist B.reversed e a' x i • B.reversed.b i := by
    rw [B.reversed_b]
    exact hAd x i.rev
  have hreg' (x) : IsHarishChandraRegular I (b * χ x) ↔
      ∀ i, cartanSliceTwist B.reversed e a' x i = 1 → realWeight B.reversed.w (-X) i = 0 := by
    rw [hreg]
    constructor
    · intro h i hi
      exact (B.reversed.realWeight_eq_zero_iff i).mpr ((B.realWeight_eq_zero_iff i.rev).mp (h i.rev hi))
    · intro h i hi
      have hrev : cartanSliceTwist B e a x i.rev.rev = 1 := by simpa using hi
      have hz : B.w i.rev.rev = 0 := (B.reversed.realWeight_eq_zero_iff i.rev).mp (h i.rev hrev)
      exact (B.realWeight_eq_zero_iff i).mpr (by simpa using hz)
  obtain ⟨N, hN, hn⟩ := exists_bound_cartanChamberProduct B.reversed hC hX.neg C χ hχ h₀ hadd e he b
    a' (fun i => ha i.rev) hAdH hAd' hreg' hΘ
  refine ⟨Real.sqrt (M * N), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hm, hn] with x hx hy hregx
  have h := mul_le_mul (hx hregx) (hy hregx) (norm_nonneg _) hM
  rw [norm_mul, norm_mul, mul_mul_mul_comm, ← norm_mul, ← pow_two] at h
  rw [hrank _ hregx, ← Real.norm_eq_abs, ← Complex.norm_real,
    hcoeff, B.prod_nonzero_eq_opposite, ← Real.sqrt_sq (norm_nonneg (Θ _)),
    ← Real.sqrt_mul (norm_nonneg _)]
  exact Real.sqrt_le_sqrt h

end Langlands.Archimedean

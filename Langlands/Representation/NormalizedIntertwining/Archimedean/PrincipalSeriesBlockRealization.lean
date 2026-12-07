import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachDistribution
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth
import Langlands.Representation.NormalizedIntertwining.Archimedean.HeightWeightedSmoothVectors

/-!
# Principal series quotients of blocks as distributional quotients

For `F = ℝ` or `ℂ`, an irreducible admissible block `π` of `GL_n(F)` whose `K`-finite functions
are the image of a `(𝔤, K)`-module map from the `K`-finite functions of a principal series with
the Banach extension property is a distributional quotient of that principal series. The
`K`-finite functions of `π` are realized as smooth vectors of a height-weighted Banach
representation on continuous functions vanishing at infinity, and the evaluation at the
identity recovers them. See the paired Markdown.
-/

noncomputable section

open Langlands.Archimedean Langlands.GeneralLinear
open scoped Manifold ContDiff Matrix.Norms.Operator ZeroAtInfty TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.PrincipalSeriesBlockRealization

open HeightWeightedSmoothVectors BlockUniformGrowth

variable {F : Type} [RCLike F] {n N : ℕ}

local notation "G" => Langlands.GeneralLinear n F
local notation "E" => (Langlands.GeneralLinear n F →C₀ ℂ)
local notation "R" => HeightWeightedRightTranslation.representation
  (A := Matrix (Fin n) (Fin n) F) (N + 1)

section Realization

variable (π : Block F n) (hN : ∀ f ∈ π.KFinite, HasWordGrowth N f)

include hN in
/-- `K`-finite functions of a block with uniform word growth `N` have height-derivative bound
`N`. -/
theorem hasHeightDerivativeBound_of_mem (f : π.KFinite) :
    HasHeightDerivativeBound F n N (f : G → ℂ) :=
  ⟨π.smooth f f.2.1, hN f f.2⟩

/-- The `K`-finite functions of a block, divided by `unitHeight ^ (N + 1)`, as smooth vectors of
the height-weighted right translation representation. -/
def blockRealization : π.KFinite →ₗ[ℂ] DerivativeSmoothVectors (matrixModel F n) R where
  toFun f := (DerivativeSmoothVectors.toSmooth (matrixModel F n) R).symm
    ⟨weightedVector (hasHeightDerivativeBound_of_mem π hN f),
      weightedVector_isSmooth (hasHeightDerivativeBound_of_mem π hN f)⟩
  map_add' f g := by
    apply (DerivativeSmoothVectors.toSmooth (matrixModel F n) R).injective
    rw [map_add]
    simp only [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    ext x
    simp [weightedVector_apply, smul_add]
  map_smul' c f := by
    apply (DerivativeSmoothVectors.toSmooth (matrixModel F n) R).injective
    rw [LinearMapClass.map_smul]
    simp only [LinearEquiv.apply_symm_apply, RingHom.id_apply]
    apply Subtype.ext
    ext x
    simp [weightedVector_apply]
    ring

theorem blockRealization_gkRep (k : Matrix.unitaryGroup (Fin n) F) (f : π.KFinite) :
    blockRealization π hN (π.gkRep k f) =
      DerivativeSmoothVectors.representation (matrixModel F n) R (Unitary.toUnits k)
        (blockRealization π hN f) := by
  apply (DerivativeSmoothVectors.toSmooth (matrixModel F n) R).injective
  rw [DerivativeSmoothVectors.toSmooth_representation]
  apply Subtype.ext
  change weightedVector (hasHeightDerivativeBound_of_mem π hN (π.gkRep k f)) =
    R (Unitary.toUnits k) (weightedVector (hasHeightDerivativeBound_of_mem π hN f))
  ext x
  rw [translate_weightedVector_apply, weightedVector_apply]
  rfl

theorem blockRealization_gkLie (X : Matrix (Fin n) (Fin n) F) (f : π.KFinite) :
    blockRealization π hN (π.gkLie (1 ⊗ₜ X) f) =
      DerivativeSmoothVectors.operator (matrixModel F n) R X (blockRealization π hN f) := by
  apply (DerivativeSmoothVectors.toSmooth (matrixModel F n) R).injective
  rw [DerivativeSmoothVectors.toSmooth_operator]
  apply Subtype.ext
  change weightedVector (hasHeightDerivativeBound_of_mem π hN (π.gkLie (1 ⊗ₜ X) f)) =
    lieDerivative (matrixModel F n) R X
      (weightedVector (hasHeightDerivativeBound_of_mem π hN f))
  rw [lieDerivative_weightedVector]
  apply weightedVector_congr
  exact kFiniteLie_one_tmul_apply_coe _ _ _ _ X f

end Realization

/-- Evaluation at the identity, rescaled by `unitHeight 1 ^ (N + 1)`, undoing the weight. -/
def weightedEval (n N : ℕ) : (Langlands.GeneralLinear n F →C₀ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => (unitHeight (1 : Langlands.GeneralLinear n F) ^ (N + 1) : ℝ) • φ 1
      map_add' := fun φ ψ => by simp [smul_add]
      map_smul' := fun c φ => by simp; ring }
    (unitHeight (1 : Langlands.GeneralLinear n F) ^ (N + 1))
    (fun φ => by
      have hpos : 0 ≤ unitHeight (1 : Langlands.GeneralLinear n F) ^ (N + 1) :=
        pow_nonneg (unitHeight_nonneg _) _
      change ‖(unitHeight (1 : Langlands.GeneralLinear n F) ^ (N + 1) : ℝ) • φ 1‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left
        ((φ.toBCF.norm_coe_le_norm 1).trans_eq ZeroAtInftyContinuousMap.norm_toBCF_eq_norm) hpos)

theorem weightedEval_translate_weightedVector {W : G → ℂ}
    (hW : HasHeightDerivativeBound F n N W) (g : G) :
    weightedEval n N (R g (weightedVector hW)) = W g := by
  change (unitHeight (1 : G) ^ (N + 1) : ℝ) • R g (weightedVector hW) 1 = W g
  rw [translate_weightedVector_apply, smul_smul, one_mul,
    mul_inv_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le (one_le_unitHeight _)).ne'), one_smul]

end Langlands.NormalizedIntertwining.Archimedean.PrincipalSeriesBlockRealization

namespace Langlands.NormalizedIntertwining.Archimedean

open PrincipalSeriesBlockRealization HeightWeightedSmoothVectors BlockUniformGrowth

variable {F : Type} [RCLike F] {n : ℕ}

/-- An irreducible admissible block that is the image of a `(𝔤, K)`-module map from the
`K`-finite functions of a principal series with the Banach extension property is a
distributional quotient of that principal series. -/
theorem distributionQuotient_of_surjective (π : Block F n) (hπ : π.IsIrreducibleAdmissible)
    {χ : ℕ → Fˣ → ℂ}
    (hχ : ∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ a b, χ i (a * b) = χ i a * χ i b)
    (hext : PrincipalSeriesBanachExtension.{0} F n χ)
    (B : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n) →ₗ[ℂ] π.KFinite)
    (hBK : ∀ k w, B (principalSeriesRep F n χ k w) = π.gkRep k (B w))
    (hBX : ∀ (X : Matrix (Fin n) (Fin n) F) w,
      B (principalSeriesLie F n χ (1 ⊗ₜ X) w) = π.gkLie (1 ⊗ₜ X) (B w))
    (hB : Function.Surjective B) :
    letI : MeasurableSpace (unitaryCompact F n) := borel _
    ∃ χ : ℕ → Fˣ → ℂ,
      (∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ a b, χ i (a * b) = χ i a * χ i b) ∧
      ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin n) (Fin n) F)) (c : Fin r → ℂ)
        (ν : Fin r → MeasureTheory.Measure (unitaryCompact F n)),
        (∀ j, MeasureTheory.IsFiniteMeasure (ν j)) ∧
        (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
        (∀ f ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
          distributionTransform F D c ν f ∈ π.KFinite) ∧
        ∀ f ∈ π.KFinite,
          ∃ f' ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
            distributionTransform F D c ν f' = f := by
  obtain ⟨N, hN⟩ := exists_uniform_hasWordGrowth π hπ
  let Rep := HeightWeightedRightTranslation.representation (A := Matrix (Fin n) (Fin n) F) (N + 1)
  have hRep : IsContinuousRepresentation Rep :=
    HeightWeightedRightTranslation.heightWeightedRightTranslation _ _
  let ι := (blockRealization π hN).comp B
  have hι : IsSmoothGKIntertwiner F n Rep (principalSeriesRep F n χ) (principalSeriesLie F n χ) ι :=
    ⟨fun k w => by
      change blockRealization π hN (B _) = _
      rw [hBK, blockRealization_gkRep]
      rfl,
     fun X w => by
      change blockRealization π hN (B _) = _
      rw [hBX, blockRealization_gkLie]
      rfl⟩
  have hfun : ∀ w : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
      (fun g => weightedEval n N
        (Rep g (DerivativeSmoothVectors.derivativeCLM (matrixModel F n) Rep [] (ι w)))) =
        ((B w : π.KFinite) : Langlands.GeneralLinear n F → ℂ) := by
    intro w
    funext g
    rw [DerivativeSmoothVectors.derivativeCLM_apply, iteratedLieDerivative_nil]
    exact weightedEval_translate_weightedVector (hasHeightDerivativeBound_of_mem π hN (B w)) g
  refine distributionQuotient_of_realization π hχ hext Rep hRep ι hι (weightedEval n N)
    (fun w => ?_) (fun f hf => ?_)
  · rw [hfun w]
    exact (B w).2
  · obtain ⟨w, hw⟩ := hB ⟨f, hf⟩
    exact ⟨w, by rw [hfun w, hw]⟩

end Langlands.NormalizedIntertwining.Archimedean

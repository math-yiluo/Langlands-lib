import Langlands.Representation.RealReductive.CartanCuspidalParabolic
import Langlands.Representation.RealReductive.CartanNegativeWeylStabilizer
import Langlands.Representation.RealReductive.RhoCoverSmoothContinuity

/-! # The attached parabolic and the vanishing Fourier coefficients -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open Classical MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- Attach a cuspidal parabolic to a θ-stable Cartan, and transfer a genuine
unitary character to the imaginary-root cover using an adapted positive system. -/
theorem exists_cartanFourierTransferData (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) {η : R.rhoCover 𝔥 Φ →* ℂˣ}
    (hη : R.IsGenuineRhoCoverCharacter 𝔥 Φ η) (hUnit : ∀ x, ‖(η x : ℂ)‖ = 1) :
    let ΦI := Φ.filter (R.IsImaginaryCartanRoot 𝔥)
    ∃ (P : ParabolicPair R) (Φ₀ : Finset (𝔥 →ₗ[ℝ] ℂ)) (ηI : R.rhoCover 𝔥 ΦI →* ℂˣ),
      P.IsCuspidal ∧
      P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype ∧
      R.IsCartanPositiveSystem 𝔥 Φ₀ ∧ Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = ΦI ∧
      (∃ X : 𝔥, ((X : R.lieAlgebra) : 𝔸) = P.regular ∧
        ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re) ∧
      R.IsGenuineRhoCoverCharacter 𝔥 ΦI ηI ∧ (∀ x, ‖(ηI x : ℂ)‖ = 1) ∧
      R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ ΦI η ηI := by
  obtain ⟨X, hX, hReg⟩ := exists_cartan_splitRegular h𝔥
  obtain ⟨P, hP, hPX, hSplit⟩ := exists_cuspidalParabolic_of_cartan_splitRegular h𝔥 hX hReg
  obtain ⟨Φ₀, hΦ₀, hImag, hAdapt⟩ := exists_adapted_cartanPositiveSystem h𝔥 hΦ X hReg
  have hsub : Φ.filter (R.IsImaginaryCartanRoot 𝔥) ⊆ Φ₀ :=
    hImag ▸ Finset.filter_subset _ _
  obtain ⟨ηI, hGenuine, hUnitI, hTransfer⟩ := exists_isImaginaryCoverTransfer h𝔥 hΦ hΦ₀ hsub hη hUnit
  exact ⟨P, Φ₀, ηI, hP, hSplit, hΦ₀, hImag, ⟨X, hPX.symm, hAdapt⟩, hGenuine, hUnitI, hTransfer⟩

/-- The attached split space has the membership description used in the coefficient formula. -/
theorem mem_splitPart_iff_of_eq_cartanSplitPart {P : ParabolicPair R}
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (X : R.lieAlgebra) :
    (X : 𝔸) ∈ P.splitPart ↔ X ∈ 𝔥 ∧ X ∈ R.pSpace := by
  rw [hSplit]
  constructor
  · rintro ⟨Y, hY, he⟩
    exact (Subtype.ext he : Y = X) ▸ hY
  · intro hX
    exact Submodule.mem_map_of_mem hX

/-- A smooth invariant integral extension has zero Fourier coefficient at an
even character. -/
theorem smoothInvariantIntegral_even_coefficient_eq_zero
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (F : R.rhoCover 𝔥 Φ → ℂ) (hF : R.IsRhoCoverSmoothOn 𝔥 Φ Set.univ F)
    (hExtend : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ ν f x)
    (η : R.rhoCover 𝔥 Φ →* ℂˣ) (hη : Continuous η)
    (hEven : ¬ R.IsGenuineRhoCoverCharacter 𝔥 Φ η) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μCover : Measure (R.rhoCover 𝔥 Φ)) [μCover.IsHaarMeasure],
      (∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover) = 0 :=
  invariantIntegralExtension_even_coefficient_eq_zero hR h𝔥 hΦ ν f F
    (continuous_of_isRhoCoverSmoothOn hR h𝔥.1 Φ F hF) hExtend η hη hEven

/-- A negative stabilizer of the transferred character forces the Fourier coefficient of
a smooth invariant integral extension to vanish. -/
theorem smoothInvariantIntegral_negativeStabilizer_coefficient_eq_zero
    (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) {Φ₀ : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hΦ₀ : R.IsCartanPositiveSystem 𝔥 Φ₀)
    (hImag : Φ₀.filter (R.IsImaginaryCartanRoot 𝔥) = Φ.filter (R.IsImaginaryCartanRoot 𝔥))
    (hAdapt : ∃ X : 𝔥, ∀ α ∈ Φ₀, ¬ R.IsImaginaryCartanRoot 𝔥 α → 0 < (α X).re)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μH : Measure (R.cartanSubgroup 𝔥))
    [μH.IsHaarMeasure] [IsMulRightInvariant μH] (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hν : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (f : R.zeroGroup → ℂ) (F : R.rhoCover 𝔥 Φ → ℂ) (hF : R.IsRhoCoverSmoothOn 𝔥 Φ Set.univ F)
    (hExtend : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ ν f x)
    {η : R.rhoCover 𝔥 Φ →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter 𝔥 Φ η)
    {ηI : R.rhoCover 𝔥 (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) →* ℂˣ}
    (hTransfer : R.IsImaginaryCoverTransfer 𝔥 Φ Φ₀ (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) η ηI)
    (hNeg : R.HasNegativeImaginaryStabilizer 𝔥 (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) ηI) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μCover : Measure (R.rhoCover 𝔥 Φ)) [μCover.IsHaarMeasure],
      (∫ x, F x * (↑((η x)⁻¹) : ℂ) ∂μCover) = 0 := by
  obtain ⟨X, hX⟩ := hAdapt
  exact invariantIntegralExtension_negativeStabilizer_coefficient_eq_zero hR h𝔥 hΦ hΦ₀ hImag hX
    μ μH ν hν f F (continuous_of_isRhoCoverSmoothOn hR h𝔥.1 Φ F hF) hExtend hη hTransfer hNeg

end Langlands.RealReductive.RealReductiveGroup

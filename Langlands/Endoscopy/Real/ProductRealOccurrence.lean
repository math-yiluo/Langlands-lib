import Langlands.Endoscopy.Real.ProductRealRho
import Langlands.Representation.RealReductive.CartanCoefficientSum
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.ZeroGroupCentre

/-! # Central action from a nonzero coefficient on the ρ-cover -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization

open MeasureTheory RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {η : R.rhoCover 𝔥 P →* ℂˣ} {Θ : R.zeroGroup → ℂ}

/-- Central covariance of a numerator determines the value on the canonical
central lift of each continuous character with nonzero coefficient. -/
theorem scalar_of_coefficient (hc : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hη : Continuous η) {c : ℂ} (hn : c ≠ 0)
    (hcoeff : R.IsRhoCoverCoefficient 𝔥 P Θ η c) (z : R.cartanCentralSubgroup 𝔥) (b : ℂ)
    (hb : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
      Θ ((z.val : R.zeroGroup) * x.val.1.val) = b * Θ x.val.1.val) :
    b = (rhoCoverCentralCharacter hc η z : ℂ) := by
  let hI := connectedRealPointsInnerType A G R hc
  let y := rhoCoverCentralLift hI P z
  let F : R.zeroGroup → ℂ := fun g => b * Θ g
  obtain ⟨s,a,he,hs,h⟩ := hcoeff
  have h₁ : R.IsRhoCoverCoefficient 𝔥 P F η (c * b) := by
    refine ⟨s,fun χ => b * a χ,he,hs,fun x hx => ?_⟩
    change R.weylDenominator 𝔥 P x * (b * Θ x.val.1.val) = _
    rw [mul_left_comm, h x hx, mul_add, Finset.mul_sum, mul_comm c b]
    simp only [mul_assoc]
  have h₂ : R.IsRhoCoverCoefficient 𝔥 P F η (c * (η y : ℂ)) := by
    refine ⟨s,fun χ => a χ * (χ y : ℂ),he,hs,fun x hx => ?_⟩
    have hy := h (y * x) ((centralLift_mul_mem_rhoCoverRegularSet hI z x).mpr hx)
    rw [weylDenominator_centralLift_mul] at hy
    change R.weylDenominator 𝔥 P x * (b * Θ x.val.1.val) = _
    rw [← hb x hx]
    simp only [map_mul, Units.val_mul, mul_assoc] at hy ⊢
    exact hy
  exact mul_left_cancel₀ hn (eq_of_isRhoCoverCoefficient hc hh hP (η := ⟨η, hη⟩) h₁ h₂)

/-- A discrete series with a regular character whose Weyl numerator has a
nonzero coefficient at the specified genuine character. -/
structure DiscreteOccurrence (R : RealReductiveGroup A G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (η : R.rhoCover 𝔥 P →* ℂˣ)
    (μ : Measure R.zeroGroup) (χ : R.splitComponent →* ℂˣ) (π : HilbertRepresentation.{v,w} G) : Prop where
  series : R.IsDiscreteSeriesModuloSplit μ χ π
  genuine : R.IsGenuineRhoCoverCharacter 𝔥 P η
  occurs : ∃ (Θ : R.zeroGroup → ℂ) (c : ℂ), IsRegularCharacterFunction π χ μ Θ ∧
    c ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 P Θ η c

variable {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {π : HilbertRepresentation.{v,w} G}

/-- The central action on vectors is determined even for elements outside
 the identity component of the Cartan. -/
theorem DiscreteOccurrence.action (h : DiscreteOccurrence R 𝔥 P η μ χ π)
    (hc : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (z : R.cartanCentralSubgroup 𝔥) (v₀ : π.Space) :
    π.action ((z.val : R.zeroGroup) : G) v₀ = (rhoCoverCentralCharacter hc η z : ℂ) • v₀ := by
  let hI := connectedRealPointsInnerType A G R hc
  let τ := π.restrict R.zeroGroup
  have hU : τ.IsUnitary := h.series.2.1.1
  have hIrr : τ.IsIrreducible := R.isIrreducible_restrict_zeroGroup hI π h.series.1
    (fun a => (↑((χ a)⁻¹) : ℂ)) h.series.2.2.2
  let g : R.zeroGroup := z.val
  obtain ⟨b,hb⟩ := Archimedean.exists_eq_scalar_of_unitary_commute τ.action hU hIrr
    (τ.action g) fun y => (show Commute g y from
      (Subgroup.mem_center_iff.mp z.property y).symm).map τ.action
  have hsc (v : π.Space) : π.action (g : G) v = b • v := by
    exact congrArg (fun f : τ.Space →L[ℂ] τ.Space => f v) hb
  obtain ⟨Θ,c,hΘ,hn,hcoeff⟩ := h.occurs
  have he := scalar_of_coefficient hc hh hP h.genuine.1 hn hcoeff z b fun x hx =>
    R.regularCharacterFunction_mul_of_mem_center hI h.series.2.2.1 hΘ g
      (R.mem_center_of_mem_center_zeroGroup hI z.property) b hsc x.val.1.val
      (R.isRegular_of_mem_rhoCoverRegularSet hc hh hP
        (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα) hx)
  exact (hsc v₀).trans (congrArg (· • v₀) he)

end Langlands.Endoscopy.Real.ProductGlobalization

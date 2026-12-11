import Langlands.Representation.RealReductive.CartanOrbitalDecay
import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.EllipticCartanConstituentFormula
import Langlands.Representation.RealReductive.SphericalFunctionProduct

/-! # Character integrability against the spherical weight from Cartan estimates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure

universe u v w

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- The spherical weight `Ξ (1 + σ)^{-r}` on `⁰G`, viewed as a complex function. -/
def sphericalXiWeight (d : R.IwasawaCoordinates) (r : ℝ) (g : R.zeroGroup) : ℂ :=
  (sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r) : ℝ)

theorem continuous_sphericalXiWeight (d : R.IwasawaCoordinates) (r : ℝ) :
    Continuous (sphericalXiWeight d r) := by
  apply Complex.continuous_ofReal.comp
  refine ((continuous_sphericalXi d).comp continuous_subtype_val).mul ?_
  refine (continuous_const.add
    (R.continuous_cartanLength_of_traceForm.comp continuous_subtype_val)).rpow_const fun g => Or.inl ?_
  change 1 + R.cartanLength (g : G) ≠ 0
  linarith [R.cartanLength_nonneg (g : G)]

private theorem norm_sphericalXiWeight (d : R.IwasawaCoordinates) (r : ℝ) (g : R.zeroGroup) :
    ‖sphericalXiWeight d r g‖ = sphericalXi d (g : G) *
      (1 + R.cartanLength (g : G)) ^ (-r) := by
  have ha : 0 ≤ 1 + R.cartanLength (g : G) := by
    linarith [R.cartanLength_nonneg (g : G)]
  rw [sphericalXiWeight, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (sphericalXi_pos d (g : G)).le (Real.rpow_nonneg ha _))]

/-- A polynomial bound for the normalized regular character and a uniform normalized
orbital bound for one spherical weight give the weight integrability criterion on `⁰G`.
The length comparison allows increasing the decay exponent along each Cartan orbit. -/
theorem exists_integrable_mul_sphericalXiWeight_of_cartanEstimates
    (hR : R.IsConnectedRealPoints) (d : R.IwasawaCoordinates)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {r₀ growth : ℝ} (hr₀ : 0 ≤ r₀) (hGrowthNonneg : 0 ≤ growth)
    (hLength : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ L : ℝ, 0 < L ∧ ∀ (s : R.cartanSubgroup 𝔥) (x : R.zeroGroup), R.IsRegular (s : G) →
        1 + R.cartanLength (s : G) ≤ L * (1 + R.cartanLength (↑(x⁻¹ * (s : R.zeroGroup) * x) : G)))
    (hOrbital : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ (μH : Measure (R.cartanSubgroup 𝔥)) (_ : μH.IsHaarMeasure) (_ : IsMulRightInvariant μH)
        (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (K : ℝ),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν ∧
      ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
        Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup)
          (sphericalXiWeight d r₀)) ν ∧
        R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν (sphericalXiWeight d r₀) s ≤ K)
    (hGrowth : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
        Real.sqrt |R.weylDiscriminant (s : G)| * ‖Θ (s : R.zeroGroup)‖ ≤
          C * (1 + R.cartanLength (s : G)) ^ growth) :
    ∃ r : ℝ, 0 ≤ r ∧ Integrable (fun g => Θ g * sphericalXiWeight d r g) μ := by
  let decay : ℝ := growth + Module.finrank ℝ R.lieAlgebra + 1
  have hDecay : 0 ≤ decay := by
    dsimp [decay]
    positivity
  let r := r₀ + decay
  let f := sphericalXiWeight d r
  have hf : Continuous f := continuous_sphericalXiWeight d r
  have hMeas : AEStronglyMeasurable Θ μ := by
    have hFull : μ.restrict {g : R.zeroGroup | R.IsRegular (g : G)} = μ :=
      Measure.restrict_eq_self_of_ae_mem (R.ae_isRegular_zeroGroup hR μ)
    rw [← hFull]
    exact hΘ.1.aestronglyMeasurable R.isOpen_regularZeroGroup.measurableSet
  have hDom (g : R.zeroGroup) :
      ‖f g‖ ≤ 1 * (1 + R.cartanLength (g : G)) ^ (-decay) * ‖sphericalXiWeight d r₀ g‖ := by
    let a := 1 + R.cartanLength (g : G)
    have ha : 0 < a := by
      dsimp [a]
      linarith [R.cartanLength_nonneg (g : G)]
    apply le_of_eq
    simp only [f, norm_sphericalXiWeight, one_mul]
    change sphericalXi d (g : G) * a ^ (-(r₀ + decay)) =
      a ^ (-decay) * (sphericalXi d (g : G) * a ^ (-r₀))
    rw [neg_add, Real.rpow_add ha]
    ring
  have hInt : Integrable (fun g => f g * Θ g) μ := by
    apply integrable_of_cartanRegularConjugates hR
    intro 𝔥 h𝔥
    obtain ⟨μH, hμH, hRight, ν, K, hComp, hK⟩ := hOrbital 𝔥 h𝔥
    obtain ⟨L, hL, hLen⟩ := hLength 𝔥 h𝔥
    obtain ⟨C, hC, hCGrowth⟩ := hGrowth 𝔥 h𝔥
    have hGap : (Module.finrank ℝ (R.cartanSplitSubspace 𝔥) : ℝ) < decay - growth := by
      have hDim : (Module.finrank ℝ (R.cartanSplitSubspace 𝔥) : ℝ) ≤
          Module.finrank ℝ R.lieAlgebra := by
        exact_mod_cast Submodule.finrank_le (R.cartanSplitSubspace 𝔥)
      dsimp [decay]
      linarith
    have hBound := orbitalDecay_of_normalizedAbsoluteCartanOrbitalIntegral_le hR h𝔥.1 ν
      hf (by norm_num : (0 : ℝ) ≤ 1) hL hDecay hLen hDom hK
    exact integrableOn_mul_of_cartanOrbitalDecay hR h𝔥 μ μH ν hComp
      (hf.aestronglyMeasurable.mul hMeas)
      (fun x {g} hg => R.regularCharacterFunction_innerConj_eq
        (connectedRealPointsInnerType A G R hR) x hχ hΘ g hg)
      (fun s hs => (hBound s hs).1) hC hGap hCGrowth (fun s hs => (hBound s hs).2)
  exact ⟨r, add_nonneg hr₀ hDecay, by simpa only [f, mul_comm (sphericalXiWeight d r _)] using hInt⟩

end Langlands.RealReductive.RealReductiveGroup

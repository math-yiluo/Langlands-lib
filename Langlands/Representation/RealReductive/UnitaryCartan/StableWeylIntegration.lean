import Langlands.Representation.RealReductive.UnitaryCartan.LieStructure

/-!
# The stable Weyl integration formula near a regular point

For `G = ∏_i U(p_i, n - p_i)` (`productUnitaryGroup ι n p`) and a regular point `γ₀`, this file
states the Weyl integration formula for functions of the characteristic polynomials supported
near those of `γ₀`: the integral over `G` of `f · (φ ∘ χ)` is the integral over a neighbourhood
`U` of `γ₀` in its centralizer of `φ(χ(u))` times the Weyl Jacobian `|det(1 - Ad(u⁻¹))|` on
`𝔤 / 𝔤_{γ₀}` times the stable orbital integral of `f` at `u`. It does not prove the statement.
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Topology Langlands.LinearLieGroup

noncomputable section

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (p : ι → ℕ)

/-- The coefficients of the characteristic polynomials of the factors of a point: the value at
`(i, k)` is the coefficient of `X ^ k` in the characteristic polynomial of `g_i`. These
polynomials are monic of degree `n`, so the coefficients determine them. -/
def charpolyCoeffs (g : productUnitaryGroup ι n p) : ι → Fin n → ℂ :=
  fun i k => (unitaryMatrices ι n p g i).charpoly.coeff k

open Classical in
/-- The Weyl Jacobian `|det (1 - Ad(u⁻¹))|` of the endomorphism induced on
`𝔤 / 𝔤_δ`, where `𝔤 = unitaryLie ι n p` and `𝔤_δ = unitaryCentralizerLie ι n p δ`; it is `0`
when `1 - Ad(u⁻¹)` does not map `𝔤_δ` into itself. -/
def unitaryWeylJacobian (δ u : productUnitaryGroup ι n p) : ℝ :=
  if hT : unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ) ≤
      (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)).comap
        (LinearMap.id - ((isExpLieAlgebra_unitaryLie ι n p).adjoint u⁻¹).toLinearMap) then
    |LinearMap.det ((unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)).mapQ
      (unitaryCentralizerLie ι n p (unitaryMatrices ι n p δ)) _ hT)|
  else 0

open Classical in
/-- **The stable Weyl integration formula near a regular point.** Let `μG` be a Haar measure,
`c > 0`, `γ₀` a regular point and `M₀` orbit measures of density `c` at `γ₀`. There are a
neighbourhood `N` of the characteristic polynomials of `γ₀` and an open neighbourhood `U` of
`γ₀` in its centralizer, consisting of regular points, such that for every continuous `φ`
vanishing off `N`, every test function `f` and every choice of stable class measures of
density `c` at the points of `U`,
`∫_G f(g) φ(χ(g)) dμG = ∫_U φ(χ(u)) · |det(1 - Ad(u⁻¹))|_{𝔤/𝔤_{γ₀}} · SO_u(f) dμ₀(u)`,
with `μ₀` the Haar measure of `M₀` on the centralizer of `γ₀`. -/
def UnitaryStableWeylIntegrationStatement : Prop :=
  ∀ (μG : Measure (productUnitaryGroup ι n p)) [IsHaarMeasure μG] (c : ℝ), 0 < c →
  ∀ γ₀ : productUnitaryGroup ι n p, IsRegularPoint ι n p γ₀ →
  ∀ M₀ : OrbitMeasures ι n p μG γ₀ c,
  ∃ N ∈ 𝓝 (charpolyCoeffs ι n p γ₀), ∃ U : Set (pointCentralizer ι n p γ₀),
    IsOpen U ∧ (∃ u ∈ U, (u : productUnitaryGroup ι n p) = γ₀) ∧
    (∀ u ∈ U, IsRegularPoint ι n p u) ∧
    ∀ φ : (ι → Fin n → ℂ) → ℂ, Continuous φ → (∀ z ∉ N, φ z = 0) →
    ∀ f, IsTestFunction ι n p f →
    ∀ S : ∀ u : pointCentralizer ι n p γ₀, u ∈ U → StableClassMeasures ι n p μG u c,
      ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG =
        ∫ u in U, (if hu : u ∈ U then φ (charpolyCoeffs ι n p u) *
          (unitaryWeylJacobian ι n p γ₀ u : ℂ) * (S u hu).stableOrbitalIntegral f else 0)
          ∂M₀.centralizer

end

end Langlands.RealReductive

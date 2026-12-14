import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayProof
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalReductionProof
import Langlands.Representation.RealReductive.EllipticOrbitalWeightProof
import Langlands.Representation.RealReductive.InvariantIntegralAnalyticInputs
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientSelbergProof

/-! # Orbital integrals of normalized inverse coefficients of discrete series -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory ComplexConjugate
open Langlands.TraceFormula (twistedOrbitFunction)
open scoped _root_.InnerProductSpace

universe u v w

/-- Convergence, elliptic continuity with local bounds and nonelliptic vanishing for the
normalized inverse coefficient. -/
theorem discreteSeriesCoefficientOrbital
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : DiscreteSeriesCoefficientOrbitalStatement.{u, v, w} R := by
  intro hR μ hμ π χ _ω hπ hDS hχ _hω x d hx b V kernel
  refine ⟨fun γ hγ measures => integrable_orbit_normalizedInverseCoefficient
      (discreteSeriesCoefficientDecay R) (invariantIntegralAnalyticInputs.1 A G R)
      hR μ hμ π χ hπ hDS hχ hx γ hγ measures,
    elliptic_normalizedInverseCoefficient (discreteSeriesCoefficientDecay R)
      (ellipticOrbitalWeight R) hR μ hμ π χ hπ hDS hχ hx, ?_⟩
  intro γ hγ hne measures
  change orbitalIntegralOn measures (R.normalizedInverseCoefficient π x d) = 0
  obtain ⟨hxK, hx1, -, -⟩ := hx
  have hcont := continuous_inv_of_action_eq_smul π χ hχ hx1
  obtain ⟨_, dπ, hHC, hinf⟩ := discreteSeriesInfinitesimalCharacterReduction R
    irreducibleAdmissibleCharacters hR μ hμ π
    ⟨hπ, hDS, χ⁻¹, hcont, fun a y => by rw [hχ, MonoidHom.inv_apply]⟩
  have hadm := R.isAdmissible_of_isIrreducible_of_scalar hR π hπ hDS.1
    (fun a => (↑((χ a)⁻¹) : ℂ)) hχ
  have hxHC : x ∈ harishChandraSpace R π.toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
    exact hxK
  have hZ := isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ hinf ⟨x, hxHC⟩
  have h0 := squareIntegrableCoefficientSelberg R hR μ hμ π
    (fun k v w => hDS.1 ⟨k, R.maximalCompact_le_zeroGroup k.2⟩ v w)
    dπ hHC.2.1 x hxK x hxHC hZ (hDS.2 x hxK x hxK) γ hγ hne measures
  have hb : R.normalizedInverseCoefficient π x d =
      fun g : R.zeroGroup => (d : ℂ) * conj ⟪x, π.action (g : G) x⟫_ℂ := by
    funext g
    have h := normalizedInverseCoefficient_inv hDS.1 x d g⁻¹
    rw [inv_inv] at h
    rw [h]
    simp [RealReductiveGroup.normalizedInverseCoefficient]
  have hfun : twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ
      (R.normalizedInverseCoefficient π x d) = fun q => (d : ℂ) * conj
        (twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ
          (fun g : R.zeroGroup => ⟪x, π.action (g : G) x⟫_ℂ) q) := by
    funext q
    refine Quotient.inductionOn q fun y => ?_
    rw [hb]
    rfl
  unfold orbitalIntegralOn at h0 ⊢
  simp only [Langlands.TraceFormula.orbitalIntegral,
    Langlands.TraceFormula.twistedOrbitalIntegral] at h0 ⊢
  rw [hfun, integral_const_mul, integral_conj, h0, map_zero, mul_zero]

end Langlands.RealReductive

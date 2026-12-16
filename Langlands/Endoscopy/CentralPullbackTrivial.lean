import Langlands.Endoscopy.CentralPullbackStatement

/-! # The identity section and the operators on the rational quotient -/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback.Central

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

universe u

/-- For the trivial central subgroup the section contributes no phase.
The character of the ambient group still acts before the inverse twist. -/
theorem trivialCenter : TrivialStatement.{u} := by
  intro G _ _ _ Γ D _ ν hR hI S R₀ I
  have hp (q : LeftQuotient Γ) : phase D S q = 1 := map_one D.χ
  constructor
  · intro φ v
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro z g
    rw [show z = 1 from Subtype.ext z.property, Subgroup.coe_one, map_one,
      Circle.coe_one, one_mul, one_mul]
  intro R T h
  constructor
  · intro x v
    apply Lp.ext
    refine (h.1 x v).trans ?_
    simp only [hp, Circle.coe_one, one_mul]
    exact (quotientRightRegular_coeFn Γ ν hR x v).symm
  have compare (d : Γ) (a : G) (v w : Lp ℂ 2 ν)
      (hw : (w : LeftQuotient Γ → ℂ) =ᵐ[ν] fun q =>
        (quotientUnitaryWeight Γ D.ω D.trivial q : ℂ) * v q) :
      T d a v = R₀ a (I w) := by
    have hi := (twistOperator_coeFn Γ D.θ D.rational ν hI w).trans
      (hI.quasiMeasurePreserving.ae_eq_comp hw)
    have hr := (quotientRightRegular_coeFn Γ ν hR a (I w)).trans
      ((hR a).quasiMeasurePreserving.ae_eq_comp hi)
    apply Lp.ext
    refine (h.2 d a v).trans ?_
    simp only [multiplier, hp, mul_one]
    exact hr.symm
  constructor
  · intro hω d a v
    apply compare d a v v
    refine Filter.Eventually.of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h g =>
      simp only [quotientUnitaryWeight_mk, hω, MonoidHom.one_apply, Circle.coe_one, one_mul]
  · intro _ hc d a v
    exact compare d a v _ (quotientCharacterMultiplier_coeFn Γ D.ω D.trivial ν hc v)

end Langlands.Endoscopy.RationalPullback.Central

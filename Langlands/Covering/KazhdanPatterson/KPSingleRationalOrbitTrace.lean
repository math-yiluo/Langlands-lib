import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof
import Langlands.TraceFormula.SingleOrbitSimpleTrace

/-! # Single rational orbit trace for a trace class operator -/

set_option autoImplicit false
noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

attribute [local instance] generalLinearSimpleTraceIsAffine generalLinearSimpleTraceSmooth

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

/-- It suffices to assume regular ellipticity of the isolated rational point at one
finite place. The test itself may have singular points in its support there. -/
def KPSingleRationalOrbitTraceStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ GLₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F GLₙ)).IsMulRightInvariant]
    (fc : C_c(AdelicGroupPoints F GLₙ, ℂ))
    (h : Integrable fc (Measure.haar : Measure (AdelicGroupPoints F GLₙ))),
    IsTraceClass (haarQuotientL2IntegratedAction F GLₙ T i hi I e hc Measure.haar fc h) →
    ∀ (v : Langlands.Global.FinitePlace F) (r₀ : rationalNormOneSubgroup F GLₙ),
      IsRegularElliptic (FiniteAdelicGL.localProjection F n v
        (AdelicGL.finite F n (GeneralLinearGroupPoints.adelicHomeomorph F n
          ((r₀ : normOneSubgroup F GLₙ) : AdelicGroupPoints F GLₙ)))) →
      let fOne := normOnePositiveAverage F GLₙ T i
        (normalizedPositiveHaarMeasure F GLₙ T i hi I e hc) fc
      ∀ d₀ : TwistedGeometricMeasures (rationalNormOneSubgroup F GLₙ)
        (MonoidHom.id (normOneSubgroup F GLₙ)) (r₀ : normOneSubgroup F GLₙ) Measure.haar,
      (∀ q : rationalNormOneSubgroup F GLₙ,
        (∃ x : normOneSubgroup F GLₙ, fOne (x⁻¹ * (q : normOneSubgroup F GLₙ) * x) ≠ 0) →
        IsTwistedConjugate (rationalNormOneSubgroup F GLₙ) (MonoidHom.id (normOneSubgroup F GLₙ))
          (q : normOneSubgroup F GLₙ) (r₀ : normOneSubgroup F GLₙ)) →
      d₀.rational Set.univ ≠ ⊤ ∧
      operatorTrace (haarQuotientL2IntegratedAction F GLₙ T i hi I e hc Measure.haar fc h) =
        d₀.term fOne

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3500 in
theorem kpSingleRationalOrbitTrace : KPSingleRationalOrbitTraceStatement.{u} := by
  classical
  intro F _ _ n T i hi _ I _ e hc _ fc h htc v r₀ hreg fOne d₀ hiso
  let G₁ := normOneSubgroup F GLₙ
  let Γ := rationalNormOneSubgroup F GLₙ
  let ν := normOneRationalQuotientHaarMeasure F GLₙ
  let : SigmaCompactSpace G₁ := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hνc : IsCompatible Γ (Measure.haar : Measure G₁) Measure.count ν :=
    normOneRationalQuotientHaarMeasure_isCompatible F GLₙ
  -- the right regular representation on the norm-one quotient
  let π := quotientRightRegular Γ ν hνc.right_invariant
  have hπnorm := norm_quotientRightRegular_apply Γ ν hνc.right_invariant
  have hπmeas := aestronglyMeasurable_quotientRightRegular_apply Γ ν hνc.right_invariant
    (Measure.haar : Measure G₁)
  have hπae := quotientRightRegular_coeFn Γ ν hνc.right_invariant
  -- passage to the norm-one quotient
  obtain ⟨hOc, hOs, hcmp⟩ := positiveQuotientTraceComparison F GLₙ T i hi I e hc fc
  let fOneC : C_c(G₁, ℂ) := ⟨⟨fOne, hOc⟩, hOs⟩
  have hOne : Integrable fOne (Measure.haar : Measure G₁) :=
    fOneC.continuous.integrable_of_hasCompactSupport fOneC.hasCompactSupport
  obtain ⟨hcmp₁, hcmp₂⟩ := hcmp h hOne π hπnorm hπmeas hπae
  -- the twist is trivial
  let θ := ContinuousMulEquiv.refl G₁
  have hθΓ : ∀ x : G₁, θ x ∈ Γ ↔ x ∈ Γ := fun _ => Iff.rfl
  have hθid : ((quotientAutomorphism Γ θ hθΓ).symm : LeftQuotient Γ → LeftQuotient Γ) = id := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  have hθν : MeasurePreserving (quotientAutomorphism Γ θ hθΓ).symm ν ν := by
    rw [hθid]
    exact MeasurePreserving.id ν
  have htwist : twistOperator Γ θ hθΓ ν hθν = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
    refine ContinuousLinearMap.ext fun φ => Lp.ext ((twistOperator_coeFn Γ θ hθΓ ν hθν φ).trans
      (Eventually.of_forall fun q => ?_))
    rw [hθid]
    rfl
  -- The isolated orbit supplies a singleton geometric expansion.
  let m := 1
  let r : Fin m → Γ := fun _ => r₀
  have hpair : ∀ j k, IsTwistedConjugate Γ (MonoidHom.id G₁) (r j : G₁) (r k : G₁) → j = k :=
    fun _ _ _ => Subsingleton.elim _ _
  have hrell (j : Fin m) : IsRegularElliptic (FiniteAdelicGL.localProjection F n v
      (AdelicGL.finite F n (GeneralLinearGroupPoints.adelicHomeomorph F n
        ((r j : G₁) : AdelicGroupPoints F GLₙ)))) := hreg
  have hcover : ∀ q ∈ Γ, (∃ x : G₁, fOne (x⁻¹ * q * x) ≠ 0) →
      ∃ j, IsTwistedConjugate Γ (MonoidHom.id G₁) (r j : G₁) q :=
    fun q hq hx => ⟨0, (hiso ⟨q, hq⟩ hx).symm⟩
  have hgeom (j : Fin m) := generalLinearNormOne_compact_closed F n v (r j) (hrell j)
  have hsupp := exists_isCompact_twistedSupport Γ θ (fun j => (r j : G₁))
    (fun j => (hgeom j).1) (fun j => (hgeom j).2) fOne hOs (fun q hq hx => hcover q hq hx)
  -- trace class on the norm-one quotient
  have htcOne : IsTraceClass ((Langlands.Analysis.integratedIsometricAction Measure.haar π hπnorm
      hπmeas fOneC (fOneC.continuous.integrable_of_hasCompactSupport
        fOneC.hasCompactSupport)).comp (twistOperator Γ θ hθΓ ν hθν)) := by
    rw [htwist, ContinuousLinearMap.comp_id]
    exact hcmp₁.1 htc
  have hexp : SimpleTraceGeometricExpansion Γ (MonoidHom.id G₁) Measure.haar fOne
      (operatorTrace (haarQuotientL2IntegratedAction F GLₙ T i hi I e hc Measure.haar fc h)) r := by
    intro mC bC mΓC bΓC μC hright hfinite hopen νC νΓC hνC hνΓC
    have hcent (j : Fin m) := @generalLinearEllipticCentralizer F _ _ n v (r j) (hrell j)
      (mC j) (bC j) (mΓC j) (bΓC j) (μC j) (hright j) (hfinite j) (hopen j) (νC j) (νΓC j)
      (hνC j) (hνΓC j)
    have hvol : ∀ j, νΓC j Set.univ ≠ ⊤ := fun j => (hcent j).1
    have hint : ∀ j, Integrable (twistedOrbitFunction (MonoidHom.id G₁) (r j : G₁) fOne) (νC j) :=
      fun j => (hcent j).2 fOne fOneC.continuous fOneC.hasCompactSupport
    refine ⟨hvol, hint, ?_⟩
    have key := @abstractSimpleTwistedTraceFormula.{u} G₁ _ _ _ _ _ _ _ _ Measure.haar _ _ Γ _ _ _
      ν hνc θ hθΓ (MeasurePreserving.id _) hθν π hπnorm hπmeas hπae fOneC htcOne hsupp m r hpair
      hcover mC bC mΓC bΓC μC hright hfinite hopen νC νΓC hνC hνΓC hvol hint
    rw [htwist, ContinuousLinearMap.comp_id] at key
    exact (hcmp₂ htc).trans key
  obtain ⟨hvol, heq⟩ := bundledGeometricTraceSum Γ (MonoidHom.id G₁) Measure.haar fOne _ r
    @hexp (fun _ => d₀)
  refine ⟨hvol 0, ?_⟩
  simpa only [m, Fin.sum_univ_one] using heq

end Langlands.TraceFormula

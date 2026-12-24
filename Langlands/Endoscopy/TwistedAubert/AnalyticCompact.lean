import Langlands.Endoscopy.TwistedAubert.AnalyticOperators
import Langlands.Representation.NormalizedIntertwining.AffineQuotientPresentation
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic

/-! # Analytic variation on fixed compact pictures -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear NormalizedIntertwining Plancherel Plancherel.UnramifiedOperatorFamily
universe u v w
variable {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]

theorem AnalyticSection.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → V)
    (h : ∀ i, AnalyticSection (f i)) : AnalyticSection (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AnalyticSection.const (0 : V)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

namespace CompactVariation
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {B C : BlockShape n} {π : Blocks.{u,v} T B} {τ : Blocks.{u,v} T C}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {η : (κ → ℂ) → Fin C.length → ℂ}

/-- A polynomial operator family restricted to an analytic parameter path. -/
theorem of_polynomial (a : ParameterCharacter T κ → V →ₗ[ℂ] W)
    (ha : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T κ)) (fun χ => a χ.val))
    {t : ℂ → κ → ℂ} (ht : AnalyticAt ℂ t 0) :
    AnalyticOperator (fun z => a (parameterPoint T (t z))) := by
  let := T.topology
  intro x
  obtain ⟨m,b,v,hv⟩ := ha x
  have h : (fun z => a (parameterPoint T (t z)) x) =
      fun z => ∑ i, regularEval T (b i) (t z) • v i := by
    funext z
    exact hv ⟨parameterPoint T (t z),Set.mem_univ _⟩
  rw [h]
  apply AnalyticSection.sum Finset.univ (fun i z => regularEval T (b i) (t z) • v i)
  intro i
  exact AnalyticSection.term _
    ((analyticOnNhd_regularEval T (b i) (t 0) (Set.mem_univ _)).comp ht) _

theorem numerator (P : RationalFamily π τ θ η) {t : ℂ → κ → ℂ} (ht : AnalyticAt ℂ t 0) :
    AnalyticOperator (fun z => P.fixedNumerator (parameterPoint T (t z))) :=
  of_polynomial P.fixedNumerator P.fixedNumerator_polynomial ht

theorem denominator (P : RationalFamily π τ θ η) {t : ℂ → κ → ℂ} (ht : AnalyticAt ℂ t 0) :
    AnalyticAt ℂ (fun z => P.denAt (t z)) 0 :=
  (analyticOnNhd_regularEval T P.den (t 0) (Set.mem_univ _)).comp ht

variable (π)

/-- Translation in the compact picture at parameter zero. -/
def translate (g : GeneralLinear n F.Carrier) (s : Fin B.length → ℂ) :
    Module.End ℂ (induced T B π 0) :=
  (parameterChartRetraction π).comp
    ((compactChartTranslation π (Equiv.refl _) g (parameterPoint T s)).comp compactRestriction)

theorem translate_analytic (g : GeneralLinear n F.Carrier) {s : ℂ → Fin B.length → ℂ}
    (hs : AnalyticAt ℂ s 0) : AnalyticOperator (fun z => translate π g (s z)) :=
  (AnalyticOperator.const (parameterChartRetraction π)).comp
    ((of_polynomial (compactChartTranslation π (Equiv.refl _) g)
      (compactChartTranslation_polynomial π (Equiv.refl _) g) hs).comp
        (AnalyticOperator.const compactRestriction))

theorem translate_apply (g : GeneralLinear n F.Carrier) (s : Fin B.length → ℂ)
    (x : induced T B π 0) : letI := T.topology
    translate π g s x = extendParameterEquiv π s 0
      ((induced T B π s).representation g (extendParameterEquiv π 0 s x)) := by
  let := T.topology
  unfold translate
  rw [LinearMap.comp_apply, LinearMap.comp_apply,← compactRestriction_extendParameterEquiv 0 s x]
  exact (congrArg (parameterChartRetraction π) (compactChartTranslation_parameterPoint π
    (Equiv.refl _) g s (extendParameterEquiv π 0 s x))).trans
      (parameterChartRetraction_apply s _)

theorem cancel (s t : Fin B.length → ℂ) (x : induced T B π s) :
    extendParameterEquiv π t s (extendParameterEquiv π s t x) = x := by
  apply compactRestriction_injective s
  rw [compactRestriction_extendParameterEquiv,compactRestriction_extendParameterEquiv]

theorem translate_zero (g : GeneralLinear n F.Carrier) : letI := T.topology
    translate π g 0 = (induced T B π 0).representation g := by
  let := T.topology
  have h (x : induced T B π 0) : extendParameterEquiv π 0 0 x = x :=
    compactRestriction_injective 0 (compactRestriction_extendParameterEquiv 0 0 x)
  ext x
  rw [translate_apply,h,h]

variable {π}

theorem numerator_translate (P : RationalFamily π τ θ η) (g : GeneralLinear n F.Carrier)
    (t : κ → ℂ) (x : induced T B π 0) :
    P.fixedNumerator (parameterPoint T t) (translate π g (θ t) x) =
    translate τ g (η t) (P.fixedNumerator (parameterPoint T t) x) := by
  let := T.topology
  rw [translate_apply,translate_apply,P.fixedNumerator_parameterPoint,
    P.fixedNumerator_parameterPoint,cancel,cancel]
  exact congrArg (extendParameterEquiv τ (η t) 0)
    (Representation.IntertwiningMap.isIntertwining _ _ (P.num t) g _)

end CompactVariation
end Langlands.Endoscopy.TwistedAubert

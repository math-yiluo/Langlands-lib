import Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorData
import Langlands.BaseChange.SigmaDiscreteSeriesRingTransport
import Langlands.Global.Factors.DistinguishedFiniteStandardEpsilon
import Langlands.Representation.RankinSelberg.FieldTransport.LocalFieldLPolynomial

/-! # Transport of a p-adic pair Euler factor to an isomorphic local field -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v uV uW

namespace Langlands.GeneralLinear

/-- The entrywise field map between two equal ranks. -/
def rankFieldMap {F : Type u} {E : Type v} [Field F] [Field E] {a b : ℕ}
    (h : a = b) (e : F ≃+* E) : GeneralLinear a F →* GeneralLinear b E := by
  subst b
  exact Matrix.GeneralLinearGroup.map e.toRingHom

end Langlands.GeneralLinear

namespace Langlands.BaseChange

open GeneralLinear Global.CuspidalPairFunctionalEquation HarmonicAnalysis MeasureTheory RankinSelberg
open Correspondence (NontrivialAdditiveCharacter LocalAdditiveHaarMeasure)
open scoped PadicField.CanonicalLocalField

/-- A forward Euler polynomial on a p-adic model certifies the pair on an
isomorphic field, with the actual additive character and measure pulled back. -/
def PadicPairEulerFieldPullbackStatement : Prop :=
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {p : ℕ} [Fact p.Prime] (K : PadicField.{v} p)
    (e : F ≃+* K.Carrier) (he : Continuous e) (hi : Continuous e.symm)
    {a b r t : ℕ} (ha : a = r + 1) (hb : b = t + 1)
    {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) K.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (t + 1) K.Carrier) W)
    (ψ : NontrivialAdditiveCharacter K) (ν : LocalAdditiveHaarMeasure K)
    (P : Polynomial ℂ),
    IsPadicSymmetricLPolynomial K ψ ν π τ P →
      AllField.RankinSelberg.IsPadicRankLPolynomial
        (completionAdditivePullback K e he ψ) (completionHaarPullback K e he hi ν)
        (π.comp (rankFieldMap ha e)) (τ.comp (rankFieldMap hb e)) P

set_option maxHeartbeats 1000000 in
theorem padicPairEulerFieldPullback :
    PadicPairEulerFieldPullbackStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ p _ K e he hi a b r t ha hb V W _ _ _ _ π τ ψ ν P hP
  subst a b
  let ψF := completionAdditivePullback K e he ψ
  let νF := completionHaarPullback K e he hi ν
  have hψ (x : F) : ψ (e x) = ψF x := rfl
  have hν : letI := borel F; letI := borel K.Carrier
      ν.measure = νF.measure.map e := by
    let := borel F
    let : BorelSpace F := ⟨rfl⟩
    exact (congrArg (fun μ : LocalAdditiveHaarMeasure K => μ.measure)
      (HarmonicAnalysis.FieldTransport.haarMeasure_symm e.symm hi he ν)).symm
  change AllField.RankinSelberg.IsPadicSymmetricLPolynomial F ψF νF
    (π.comp (fieldEquiv (r + 1) e he hi).toMonoidHom)
    (τ.comp (fieldEquiv (t + 1) e he hi).toMonoidHom) P
  unfold IsPadicSymmetricLPolynomial at hP
  unfold AllField.RankinSelberg.IsPadicSymmetricLPolynomial
  by_cases h : t ≤ r
  · rw [ite_eq_left h] at hP ⊢
    exact (RankinSelberg.FieldTransport.isLocalPairLPolynomial_comp_iff e he hi hψ hν π τ P).mp hP
  · rw [ite_eq_right h] at hP ⊢
    exact (RankinSelberg.FieldTransport.isLocalPairLPolynomial_comp_iff e he hi hψ hν τ π P).mp hP

/-- Temperedness of the pulled-back action implies temperedness on the p-adic model. -/
theorem isTempered_of_rankFieldMap {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {p : ℕ} [Fact p.Prime] (K : PadicField.{v} p)
    (e : F ≃+* K.Carrier) (he : Continuous e) (hi : Continuous e.symm)
    {a b : ℕ} (h : a = b) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear b K.Carrier) V)
    (ht : IsTemperedRep (π.comp (rankFieldMap h e))) :
    K.canonicalTopologicalData.IsTempered π := by
  subst a
  let g := fieldEquiv b e he hi
  change IsTemperedRep (π.comp g.toMonoidHom) at ht
  have hback := ht.comp_continuousMulEquiv g.symm
  have heq : (π.comp g.toMonoidHom).comp g.symm.toMonoidHom = π := by
    ext x y
    change π (g (g.symm x)) y = π x y
    rw [g.apply_symm_apply]
  rw [heq] at hback
  exact (isTemperedRep_iff_isTempered K.canonicalTopologicalData π).mp hback

end Langlands.BaseChange

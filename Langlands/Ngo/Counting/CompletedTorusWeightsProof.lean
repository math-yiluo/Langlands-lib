import Langlands.Ngo.Counting.CompletedTorusWeights
import Langlands.Ngo.Counting.CompletedTorusComparisonProof
import Langlands.Endoscopy.Weighted.GeometricTorusClassProof
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.Endoscopy.LocalDuality.ComponentsProof

/-! # Inverse dual parameters on the completed torus quotient -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality Endoscopy.Weighted Representation Multiplicative

universe u v

set_option maxHeartbeats 1000000 in
private theorem compareCharacters (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    {P : Type v} [CommGroup P] (s : P ≃* P)
    (b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s))
    (c : TwistCoinvariants s ≃* Multiplicative (torusAction F K T).Coinvariants)
    (ct : CommGroup.torsion (TwistCoinvariants s) ≃* TorusClasses F K T)
    (hct : ∀ t, ofAdd (ct t).toAdd.val = c t.val)
    (h : ∀ d, IsTorusClassMap F K T d → ∀ y, ct (b y) = (d y)⁻¹ ∧
      ∀ κ : fixedDual (torusAction F K T),
        torsionRestriction (torusAction F K T) κ (ct (b y)) =
        torsionRestriction (torusAction F K T) κ⁻¹ (d y)) :
    IsTwistCharacterComparison F K T s b c := by
  unfold IsTwistCharacterComparison
  intro Y w
  obtain ⟨d, hd, hu⟩ := (torusDuality F K T hT).1.2.2.1
  have hw (κ : fixedDual Y) : w κ⁻¹ =
      ((torsionRestriction Y κ).comp d.toMonoidHom).comp b.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro t
    obtain ⟨y, rfl⟩ := b.surjective t
    change onCoinvariants Y κ⁻¹ (c (b y).val) = torsionRestriction Y κ (d (b.symm (b y)))
    rw [b.symm_apply_apply, ← hct]
    have hκ := (h d hd y).2 κ⁻¹
    rw [inv_inv] at hκ
    exact hκ
  refine ⟨⟨d, ⟨hd, ?_, hw⟩, fun d' hd' => hu d' hd'.1⟩, ?_⟩
  · intro y
    rw [← hct, (h d hd y).1]
    rfl
  · intro χ
    have hfg := (cocharacter_finite_locallyConstant F K T hT).1
    obtain ⟨κ, hκ⟩ := torsionRestriction_surjective Y (χ.comp d.symm.toMonoidHom)
    refine ⟨κ, (hw κ).trans ?_⟩
    rw [hκ]
    apply MonoidHom.ext
    intro t
    exact congrArg χ (d.symm_apply_apply (b.symm t))

set_option maxHeartbeats 1800000 in
/-- Keep the extension field abstract while combining the two comparisons.
The predicate `J` retains the condition on the completed point map. -/
private theorem completedCharacters (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F])
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    (τ : L ≃ₐ[F] L) (hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L)) :
    let K := SeparableClosure F
    let I := separableInertia F
    let A := affinePoints T.toGrp (CommAlgCat.of F K)
    let Y := torusAction F K T
    let C := Multiplicative (Coinvariants (Y.comp I.subtype))
    let s := picardAut M L τ hτ
    let φ := picardClass M L
    ∀ (J : (fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp)) → Prop),
    (TrivialOnInertia I A ∧
      ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
        (D : IntegralModel.BoundedTorusModel T) (e : PicardPoints D.neutral L ≃* C),
        let q := e.toMonoidHom.comp (neutralProjection M D hM L)
        J j ∧ IsKottwitzComponentMap F T hT j φ q ∧
        (∃! b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s),
          IsFrobeniusComparison I Fr j s φ b) ∧
        ∃! c : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants,
          (∀ p x, q p = ofAdd (Coinvariants.mk (Y.comp I.subtype) x) →
            c (twistClass s p) = ofAdd (Coinvariants.mk Y x)) ∧
          ∃ ct : CommGroup.torsion (TwistCoinvariants s) ≃* TorusClasses F K T,
            ∀ t, ofAdd (ct t).toAdd.val = c t.val) →
    ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
      (D : IntegralModel.BoundedTorusModel T) (e : PicardPoints D.neutral L ≃* C)
      (b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s))
      (c : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants),
      let q := e.toMonoidHom.comp (neutralProjection M D hM L)
      J j ∧ IsKottwitzComponentMap F T hT j φ q ∧
      IsFrobeniusComparison I Fr j s φ b ∧
      (∀ p x, q p = ofAdd (Coinvariants.mk (Y.comp I.subtype) x) →
        c (twistClass s p) = ofAdd (Coinvariants.mk Y x)) ∧
      IsTwistCharacterComparison F K T s b c := by
  intro K I A Y C s φ J data
  obtain ⟨_, j, D, e, hj, hk, ⟨b, hb, _⟩, c, ⟨hc, ct, hct⟩, _⟩ := data
  let q := e.toMonoidHom.comp (neutralProjection M D hM L)
  have hgeo := geometricTorusClass F T hT Fr hFr _ _ j s φ q hk b hb c hc ct hct
  exact ⟨j, D, e, b, c, hj, hk, hb, hc, compareCharacters F K T hT s b c ct hct hgeo⟩

set_option maxHeartbeats 1600000 in
/-- Use the geometric component formula, then transport every complex
character through the unique cup class map. -/
theorem completedTorusWeights : CompletedTorusWeightsStatement.{u} := by
  intro F _ _ _ _ Fr hFr K I L τ
  have h := completedTorusComparison F Fr hFr
  refine ⟨h.choose, ?_⟩
  intro T hT M _ hM
  have hp := h.choose_spec T hT M hM
  have ha := completedCharacters F Fr hFr T hT M hM (CompletedField F)
    (completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))) h.choose
    (IsCompletedPointMap F T.toGrp)
  have hc := ha (by with_reducible exact hp)
  with_reducible exact hc

end Langlands.Ngo.Counting

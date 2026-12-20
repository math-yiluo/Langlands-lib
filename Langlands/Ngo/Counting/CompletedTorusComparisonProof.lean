import Langlands.Ngo.Counting.CompletedTorusComparison
import Langlands.Ngo.Counting.CompletedPicardProof
import Langlands.Ngo.Counting.CompletedComponentProof

/-! # The two comparisons on the same completed Picard quotient -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy BaseChange.Unitary
open Endoscopy.LocalDuality Endoscopy.Weighted Representation Multiplicative

universe u

set_option maxHeartbeats 900000 in
private theorem torusTwists (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F])
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    let K := SeparableClosure F
    let I := separableInertia F
    let Y := torusAction F K T
    let C := Multiplicative (Coinvariants (Y.comp I.subtype))
    let sC := Local.inertiaCoinvariantAction I Fr Y
    ∀ (P : Type*) [CommGroup P] (s : P ≃* P) (q : P →* C),
      Function.Surjective q → (∀ p, q (s p) = sC (q p)) →
      (∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s d)⁻¹ = k) →
      ∃! c : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants,
        (∀ p x, q p = ofAdd (Coinvariants.mk (Y.comp I.subtype) x) →
          c (twistClass s p) = ofAdd (Coinvariants.mk Y x)) ∧
        ∃ ct : CommGroup.torsion (TwistCoinvariants s) ≃* TorusClasses F K T,
          ∀ t, ofAdd (ct t).toAdd.val = c t.val := by
  intro K I Y C sC P _ s q hq he hLang
  have hs : ∀ x, sC (ofAdd (Coinvariants.mk (Y.comp I.subtype) x)) =
      ofAdd (Coinvariants.mk (Y.comp I.subtype) (Y Fr x)) := fun _ => rfl
  have hY := cocharacter_finite_locallyConstant F K T hT
  have hfg := hY.1
  have ho := hY.2
  have : Group.FG C := AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp
    (Coinvariants.instFinite (Y.comp I.subtype)))
  have hf : IsFrobeniusLift I Fr := ((localFrobenius.{u,u,u} F K).2 Fr hFr).1
  exact frobeniusCoinvariants _ I Fr hf _ Y ho sC hs P s q hq he hLang

set_option maxHeartbeats 1800000 in
private theorem jointComparison (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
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
    ∀ (J : (fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp)) → Prop)
      (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
      (D : IntegralModel.BoundedTorusModel T), J j →
    (IsTorus T.toGrp →
      let Y := torusAction F K T
      let C := Multiplicative (Coinvariants (Y.comp I.subtype))
      ∀ (sC : C ≃* C), (∀ m, sC (ofAdd (Coinvariants.mk (Y.comp I.subtype) m)) =
      ofAdd (Coinvariants.mk (Y.comp I.subtype) (Y Fr m))) →
      ∀ (q : PicardPoints M L →* C), Function.Surjective q → (∀ p, q (s p) = sC (q p)) →
      (∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s d)⁻¹ = k) → TrivialOnInertia I A ∧
        ∃! b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s),
          IsFrobeniusComparison I Fr j s φ b) →
    (let Y := torusAction F K T
     let C := Multiplicative (Coinvariants (Y.comp I.subtype))
     let s := picardAut M L τ hτ
     let sC := Local.inertiaCoinvariantAction I Fr Y
     ∃ e : PicardPoints D.neutral L ≃* C,
      let q := e.toMonoidHom.comp (neutralProjection M D hM L)
      IsKottwitzComponentMap F T D.isTorus j φ q ∧ Function.Surjective q ∧
      (∀ p, q (s p) = sC (q p)) ∧
      ∀ n : ℕ, 0 < n → ∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s^[n] d)⁻¹ = k) →
    TrivialOnInertia I A ∧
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
          ∀ t, ofAdd (ct t).toAdd.val = c t.val := by
  intro K I A Y C s φ J j D hj hb hE
  let e := hE.choose
  have hk := hE.choose_spec.1
  have hq := hE.choose_spec.2.1
  have he := hE.choose_spec.2.2.1
  have hl := hE.choose_spec.2.2.2
  let q := e.toMonoidHom.comp (neutralProjection M D hM L)
  let sC := Local.inertiaCoinvariantAction I Fr Y
  have hs : ∀ x, sC (ofAdd (Coinvariants.mk (Y.comp I.subtype) x)) =
      ofAdd (Coinvariants.mk (Y.comp I.subtype) (Y Fr x)) := fun _ => rfl
  have hLang : ∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s d)⁻¹ = k := hl 1 Nat.one_pos
  have hB := hb hT sC hs q hq he hLang
  have htr := hB.1
  have hcomp := hB.2
  have hc := torusTwists F Fr hFr T hT (PicardPoints M L) s q hq he hLang
  exact ⟨htr, j, D, e, hj, hk, hcomp, hc⟩

set_option maxHeartbeats 1450000 in
/-- Use the neutral bounded model for the component map. The same Lang
solutions on its kernel give both the torsion and full comparisons. -/
theorem completedTorusComparison : CompletedTorusComparisonStatement.{u} := by
  intro F _ _ _ _ Fr hFr K I L τ
  have hP := completedPicard F Fr hFr
  let hτ := hP.choose
  have hp := hP.choose_spec
  refine ⟨hτ, ?_⟩
  intro T hT M _ hM
  have : IsAffine T.X.left := hT.isMultiplicativeType.isAffine
  have : LocallyOfFiniteType T.X.hom := hT.isMultiplicativeType.locallyOfFiniteType
  have : Smooth M.group.X.hom := hM
  have : ConnectedSpace (integralSpecialFibre F M.group).X.left :=
    connectedSpace_baseChange_of_geometricallyConnected M.group (IntegralModel.residueBaseMap ↥𝒪[F])
  have hjm := (hp T M).2.2
  let j := hjm.choose
  have hj := hjm.choose_spec.1
  have hb := hjm.choose_spec.2.2.2
  let D := Classical.choice (IntegralModel.BoundedTorusModel.nonempty T hT)
  have hE := completedComponent F Fr hFr hτ T D M hM j hj
  have ha := jointComparison F Fr hFr T hT M hM (CompletedField F)
    (completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))) hτ
    (IsCompletedPointMap F T.toGrp) j D
  have ha₁ := ha hj
  have ha₂ := ha₁ (by with_reducible exact hb)
  have hc := ha₂ (by with_reducible exact hE)
  with_reducible exact hc

end Langlands.Ngo.Counting

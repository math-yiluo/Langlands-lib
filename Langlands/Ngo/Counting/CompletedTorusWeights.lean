import Langlands.Ngo.Counting.CompletedTorusComparison

/-! # Characters on the completed Picard group and the local cup pairing -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality Endoscopy.Weighted Representation Multiplicative

universe u v

/-- Geometric Frobenius evaluation gives the inverse of the cup class.
The character from the inverse dual parameter on all twists restricts to
the transported arithmetic character. Every character has such an extension. -/
def IsTwistCharacterComparison (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) {P : Type v} [CommGroup P]
    (s : P ≃* P) (b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s))
    (c : TwistCoinvariants s ≃* Multiplicative (torusAction F K T).Coinvariants) : Prop :=
  let Y := torusAction F K T
  let w := fun κ : fixedDual Y => ((onCoinvariants Y κ).comp c.toMonoidHom).comp
    (CommGroup.torsion (TwistCoinvariants s)).subtype
  (∃! d, IsTorusClassMap F K T d ∧
    (∀ y, c (b y).val = (ofAdd (d y).toAdd.val)⁻¹) ∧
    ∀ κ : fixedDual Y, w κ⁻¹ =
      ((torsionRestriction Y κ).comp d.toMonoidHom).comp b.symm.toMonoidHom) ∧
  ∀ χ : TorusH1 F K T →* ℂˣ, ∃ κ : fixedDual Y, w κ⁻¹ = χ.comp b.symm.toMonoidHom

set_option maxHeartbeats 1800000 in
/-- Transport of the weighting character in the torus case of the local mass
formula, using the completed point map and the neutral Kottwitz projection. -/
def CompletedTorusWeightsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let K := SeparableClosure F
    let I := separableInertia F
    let L := CompletedField F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    ∃ hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
        (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth),
        let A := affinePoints T.toGrp (CommAlgCat.of F K)
        let Y := torusAction F K T
        let C := Multiplicative (Coinvariants (Y.comp I.subtype))
        let s := picardAut M L τ hτ
        let φ := picardClass M L
        ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
          (D : IntegralModel.BoundedTorusModel T) (e : PicardPoints D.neutral L ≃* C)
          (b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s))
          (c : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants),
          let q := e.toMonoidHom.comp (neutralProjection M D hM L)
          IsCompletedPointMap F T.toGrp j ∧ IsKottwitzComponentMap F T hT j φ q ∧
          IsFrobeniusComparison I Fr j s φ b ∧
          (∀ p x, q p = ofAdd (Coinvariants.mk (Y.comp I.subtype) x) →
            c (twistClass s p) = ofAdd (Coinvariants.mk Y x)) ∧
          IsTwistCharacterComparison F K T s b c

end Langlands.Ngo.Counting

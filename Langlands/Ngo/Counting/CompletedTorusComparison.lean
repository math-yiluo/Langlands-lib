import Langlands.Ngo.Counting.CompletedComponent
import Langlands.Ngo.Counting.FrobeniusCoinvariants

/-! # Torus cohomology and twists of the completed local Picard quotient -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality Endoscopy.Weighted Representation Multiplicative

universe u

set_option maxHeartbeats 1800000 in
/-- For a smooth geometrically connected model of a torus, geometric Frobenius
identifies first Galois cohomology with the torsion twists. The component map
also identifies all twists with the Galois coinvariants of the cocharacters. -/
def CompletedTorusComparisonStatement : Prop :=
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
        TrivialOnInertia I A ∧
        ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp))
          (D : IntegralModel.BoundedTorusModel T) (e : PicardPoints D.neutral L ≃* C),
          let q := e.toMonoidHom.comp (neutralProjection M D hM L)
          IsCompletedPointMap F T.toGrp j ∧ IsKottwitzComponentMap F T hT j φ q ∧
          (∃! b : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s),
            IsFrobeniusComparison I Fr j s φ b) ∧
          ∃! c : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants,
            (∀ p x, q p = ofAdd (Coinvariants.mk (Y.comp I.subtype) x) →
              c (twistClass s p) = ofAdd (Coinvariants.mk Y x)) ∧
            ∃ ct : CommGroup.torsion (TwistCoinvariants s) ≃* TorusClasses F K T,
              ∀ t, ofAdd (ct t).toAdd.val = c t.val

end Langlands.Ngo.Counting

import Langlands.Ngo.Counting.CompletedPointDescent
import Langlands.Endoscopy.StableOrbit.FixedStabilizer

/-! # Rational translates in the completed unramified action -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.StableOrbit
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function ValuativeRel Endoscopy.TwistedConjugacy

universe u

/-- Equality of rational translates is preserved and reflected on inertia-fixed
points. The maps commute with the stabilizer coordinates, and periodic completed
transporters suffice to test conjugacy over the separable closure. -/
def CompletedActionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (Z : Over (Spec (.of F))) [IsSeparated Z.hom]
    (b : SchemeAction G Z) (x y : Over.mk (𝟙 (Spec (.of F))) ⟶ Z),
    let K := SeparableClosure F
    let I := separableInertia F
    let L := CompletedField F
    let B := G.affinePoints (CommAlgCat.of F K)
    let R := rationalPoints (baseChanged F L G)
    let e := baseChangeCoeffEquiv F L G
    ∀ (i : fixedGroup I B →* R), IsCompletedPointMap F G i →
      (∀ a, b.act a.val (fixedSection K x).val = (fixedSection K y).val ↔
        b.act (e (i a)) (fixedSection L x).val = (fixedSection L y).val) ∧
      ∀ (T : CommGroupScheme (Spec (.of F))) (_hT : IsTorus T.toGrp)
        (t : T.toGrp ≅ fibreGroup b x),
        let A := affinePoints T.toGrp (CommAlgCat.of F K)
        (∀ j : fixedGroup I A →* rationalPoints (baseChanged F L T.toGrp),
          IsCompletedPointMap F T.toGrp j →
          ∀ a u, u.val = (coefficientStabilizerEquiv K b x t a.val).val ↔
            e (i u) = (coefficientStabilizerEquiv L b x t
              (baseChangeCoeffEquiv F L T.toGrp (j a))).val) ∧
        ∀ Fr : Gal(K/F), LocalGalois.SepClosed.absoluteResidueHom F K Fr =
          Galois.FiniteField.geometricFrobenius 𝓀[F] →
          let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
          let σ := rationalConjugate F L G τ
          (∃ a : B, b.act a (fixedSection K x).val = (fixedSection K y).val) ↔
            ∃ g : R, (∃ n : ℕ, 0 < n ∧ IsPeriodicPt σ n g) ∧
              b.act (e g) (fixedSection L x).val = (fixedSection L y).val

end Langlands.Ngo.Counting

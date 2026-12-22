import Langlands.Ngo.Counting.CompletedPicard
import Langlands.Endoscopy.StableOrbit.FixedStabilizer

/-! # Identification of Galois and completed Frobenius fixed sections -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle Endoscopy.StableOrbit MulAction
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function ValuativeRel

universe u

/-- Rational points exhaust the Galois fixed sections and the completed
Frobenius fixed sections. The resulting comparison respects rational actions. -/
def CompletedSectionsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    ∀ (K : Type u) [Field K] [Algebra F K] [IsGalois F K] (Z : Over (Spec (.of F))),
      let L := CompletedField F
      let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
      letI := galoisOnSections K Z
      letI := galoisOnSections L Z
      let X := fixedPoints Gal(K/F) (cover F K ⟶ Z)
      let Y := {p : cover F L ⟶ Z // τ • p = p}
      Bijective (fun x : Over.mk (𝟙 (Spec (.of F))) ⟶ Z => fixedSection K x) ∧
      ∃! f : X ≃ Y, (∀ x, (f (fixedSection K x)).val = (fixedSection L x).val) ∧
        ∀ (G : GroupScheme (Spec (.of F))) (b : SchemeAction G Z)
          (g : rationalPoints G) (p q : X),
          b.act (baseChangeCoeffEquiv F K G (rationalExtend F K G g)) p.val = q.val ↔
          b.act (baseChangeCoeffEquiv F L G (rationalExtend F L G g)) (f p).val = (f q).val

end Langlands.Ngo.Counting

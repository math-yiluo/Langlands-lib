import Langlands.Endoscopy.Weighted.StableToralClass
import Langlands.Endoscopy.Weighted.ToralConjugation

/-! # The maximal torus of a rational point of a regular Lie class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality GeometricLie
open scoped _root_.CategoryTheory.MonObj

/-- A regular toral class has full torus stabilizers. Each conjugator
witnessing membership induces the specified isomorphism of geometric tori. -/
def RegularToralStabilizerStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)
    (X : ToralPoint (pinningDatum d) K), ToralRegular X →
    ∀ Y ∈ stableToralClass d X,
      (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
        IsMaximalTorus j ∧ (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j) ∧
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j →
      ∀ t : lieKernel d.toSplitPinning.torus.toGrp K,
      (∀ χ, (Lie.characterValue χ t.val : DualNumber K).snd = X χ) →
      ∀ g : Lie.AffinePoints G K,
      adjoint G K g (extend K G Y).val = Additive.ofMul
        (Lie.kernelBaseChangeEquiv F K G K (Lie.targetMap d.toSplitPinning.inclusion K t)) →
      let C := CommGroupScheme.baseChange (algebraBaseMap F K)
      ∃! c : C.obj T ≅ C.obj d.torus, ConjugatesTori K j d.inclusion g c

end Langlands.Endoscopy.Weighted

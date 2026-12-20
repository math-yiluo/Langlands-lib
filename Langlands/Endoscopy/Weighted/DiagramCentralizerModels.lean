import Langlands.Endoscopy.Weighted.LeviIntersection
import Langlands.Endoscopy.Weighted.UnramifiedTwistComparison

/-! # Simultaneous hyperspecial intersections in the ambient and Levi centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme Langlands.Geometry.Building

universe u v w

attribute [local instance] twistedLeviTopology

/-- For every choice of intersected model on the Levi side one may use
one torus in the two integral centralizers, with compatible closed maps.
The inclusion of centralizers is itself a split-torus centralizer. -/
def DiagramCentralizerModelsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j),
    m ≫ P.adjoint.hom = P.leviAdjoint.asIso.hom ≫ m ∧
    (∃ (L : GroupScheme (Spec (CommRingCat.of F))) (k : L ⟶ M),
      IsConnectedFixed P.leviAdjoint k) ∧
    ∀ (L : GroupScheme (Spec (CommRingCat.of F))) (k : L ⟶ M),
      IsConnectedFixed P.leviAdjoint k →
      (∃ N, IsIntersectedModel k N T.levi) ∧
      ∀ N, IsIntersectedModel k N T.levi →
        ∃ (C : CentralizerModel P) (f : L ⟶ P.D) (t : C.torus.toGrp ⟶ L),
          f ≫ P.incl = k ≫ m ∧ t ≫ f = C.t ∧ t ≫ k = C.tM ∧
          (∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ P.D),
            IsSplitSubtorus a ∧ (torusCentralizer a).IsRepresentedBy f) ∧
          IsMaximallySplitMaximalTorus t ∧
          IsIntersectedModel P.incl C.model T.ambient ∧ IsIntersectedModel f N C.model ∧
          IsIntersectedModel t C.torusModel N ∧ IsIntersectedModel C.t C.torusModel C.model

end Langlands.Endoscopy.Weighted

import Langlands.Endoscopy.MW.LeviInnerOrigin
import Langlands.Endoscopy.MW.LeviSpaceEmbedding
import Langlands.Endoscopy.MW.PointNorm

/-! # Endoscopic Levi charts at rational points of the smaller space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison CentralFibre SimultaneousTransfer SpaceNorm

attribute [local instance] SplitPinning.towerAffine

namespace LeviNorm

/-- The embedding in coordinates at two pinned origins, with both
identifications of tori retained as isomorphisms. -/
def EmbeddingSquare {F : Type} [Field F] {G M H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    {α : G ≅ G} {β : M ≅ M} (L : Inclusion α β) (i : J ⟶ H)
    (n : NormChart (geometricTwist β) (Iso.refl (geometricGroup J)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (S : EndoscopicSpace n.P β J) (T : EndoscopicSpace N.P α H) (f : S.Points → T.Points) : Prop :=
  EmbedsSpace L i n N S T f ∧
  ∃ (e : Origins n.P (geometricTwist β)) (E : Origins N.P (geometricTwist α))
    (s : rationalPoints n.P.torus.toGrp ≃* rationalPoints N.P.torus.toGrp)
    (r : rationalPoints n.Q.torus.toGrp ≃* rationalPoints N.Q.torus.toGrp)
    (x : rationalPoints (geometricGroup G)),
    E.val = N.e ∧ L.geometric e.val = (rationalTwist (geometricTwist α)).conj x E.val ∧
    (∀ t, r (n.ξPoints t) = N.ξPoints (s t)) ∧
    (∀ t, L.linear (n.sourceT t) = x⁻¹ * N.sourceT (s t) * x) ∧
    (∀ v, geomMap i (n.targetT v) = N.targetT (r v)) ∧
    ∀ g, f (S.pair g (classOf e)) = T.pair (geomMap i g) (classOf E)

end LeviNorm
open LeviNorm

/-- At a fixed point and its image the endoscopic embedding has a
rational Levi chart and the two rational norm charts are aligned. -/
def LeviFixedAlignmentStatement : Prop :=
  ∀ {F : Type} [Field F] {G M H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : M ≅ M} (L : Inclusion α β) (A : ParabolicPair H) [IsAffineHom A.M.X.hom]
    (n : NormChart (geometricTwist β) (Iso.refl (geometricGroup A.M)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (S : EndoscopicSpace n.P β A.M) (T : EndoscopicSpace N.P α H) (f : S.Points → T.Points) {ξ},
    S.IsInduced ξ → Independent n S → EmbeddingSquare L A.m n N S T f →
    ∀ a : S.Fixed, ∃ b : T.Fixed, b.val = f a.val ∧
      ∀ (φ : A.M ≅ A.M) (θ : H ≅ H) (d : NormData β φ) (D : NormData α θ),
        S.AtPoint a φ → T.AtPoint b θ → AtFixed n S a φ d → AtFixed N T b θ D →
        ∃ (o : A.Origin θ) (R : Inclusion θ φ),
          o.z = 1 ∧ o.actM = φ ∧ IsSpaceChart θ φ A.m 1 (A.leviPoints θ) ∧
          R.i = A.m ∧ R.z = 1 ∧ Aligned L R d.chart D.chart

end Langlands.Endoscopy.MW

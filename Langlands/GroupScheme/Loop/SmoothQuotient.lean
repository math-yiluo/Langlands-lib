import Langlands.AlgebraicGeometry.IndSchemeQuotient
import Langlands.GroupScheme.Loop.GenericComparison

/-! # Smooth local loop representatives and quotients on geometric points -/

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Loop

open IndSchemePresentation

/-- Over a smooth surjective affine cover of the coefficient scheme, a framed
smooth affine torsor admits a representative by a loop. -/
def LocalLoopRepresentativesStatement : Prop :=
  ∀ {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [Smooth G.X.hom] [IsAffineHom G.X.hom] (A : CommAlgCat.{u} k) (x : Grassmannian G A),
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      Smooth ((algSpec k).map f.op).left ∧ Surjective ((algSpec k).map f.op).left ∧
      mapGrassmannian G f x ∈ Set.range (ofCoset G B)

/-- The morphism of framed torsor functors associated to a generic isomorphism
admits smooth local lifts and is a quotient map on geometric points. -/
def SmoothQuotientStatement : Prop :=
  LocalLoopRepresentativesStatement.{u} ∧
  ∀ {K : Type u} [Field K] [IsAlgClosed K]
    (H G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [Smooth H.X.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (i : H ⟶ G) (p : grassmannian H ⟶ grassmannian G), IsLoopMap i p →
    IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map i) →
    HasSmoothLocalLifts p ∧
    ∀ (P : IndSchemePresentation (grassmannian H)) (Q : IndSchemePresentation (grassmannian G)),
      letI := P.geometricTopology
      letI := Q.geometricTopology
      _root_.Topology.IsQuotientMap (p.app (CommAlgCat.of (CommRingCat.of K) K))

end Langlands.GroupScheme.Loop

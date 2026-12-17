import Langlands.AlgebraicGeometry.IndSchemeContinuity
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Topology.Maps.Basic

/-! # Geometric quotient maps from smooth local lifting -/

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

/-- On each affine test, every section of the target lifts over a smooth
surjective morphism from another affine test. -/
def HasSmoothLocalLifts {k : CommRingCat.{u}} {F G : CommAlgCat.{u} k ⥤ Type v}
    (α : F ⟶ G) : Prop :=
  ∀ (A : CommAlgCat.{u} k) (x : G.obj A), ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B),
    Smooth ((algSpec k).map f.op).left ∧ Surjective ((algSpec k).map f.op).left ∧
    ∃ y : F.obj B, α.app B y = G.map f x

/-- Smooth local lifts imply the quotient property for the final topologies
on geometric points. -/
def GeometricQuotientStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {F G : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)
    (Q : IndSchemePresentation (k := CommRingCat.of K) G) (α : F ⟶ G),
    HasSmoothLocalLifts (k := CommRingCat.of K) α →
    letI := P.geometricTopology
    letI := Q.geometricTopology
    _root_.Topology.IsQuotientMap (α.app (CommAlgCat.of K K))

end Langlands.IndSchemePresentation

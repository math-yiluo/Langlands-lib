import Langlands.Ngo.Hitchin.PointEvaluationStatement

/-! # Restriction of sections to length at most two

A finite subscheme formulation of first-jet interpolation in Ngô, Lemma 4.7.2.
-/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin

/-- The restriction of sections of a positive weighted bundle to any closed
subscheme of length at most two is surjective when `deg D > 2g`. -/
def FirstJetStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ (C : Over X.left), HasSplitPresentation D C →
    ∀ (R : Type u) [CommRing R] [Algebra k R] [Module.Finite k R], Module.finrank k R ≤ 2 →
    ∀ (j : Spec (CommRingCat.of R) ⟶ X.left) [IsClosedImmersion j],
    j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) →
    ∀ y : Over.mk j ⟶ C, ∃ s : Over.mk (𝟙 X.left) ⟶ C, Over.homMk j (by simp) ≫ s = y

end Langlands.Ngo.Hitchin

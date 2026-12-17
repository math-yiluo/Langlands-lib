import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.SchemeActionStabilizer
import Langlands.AlgebraicGeometry.Picard.QuasiFiniteAmplePullbackStatement
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Orbit maps of proper groups at sections with finite stabilizer -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.GroupScheme

/-- For an action of a proper group scheme on a separated scheme, a section
with finite stabilizer has a finite orbit map. Every ample line bundle on the
scheme acted on pulls back to an ample line bundle on the group. -/
def FiniteOrbitMapStatement : Prop :=
  ∀ (S : Scheme.{u}) (G : GroupScheme S) (X : Over S) (b : SchemeAction G X)
    (x : Over.mk (𝟙 S) ⟶ X), IsProper G.X.hom → IsSeparated X.hom →
    IsFinite (pullback.snd (ActionStabilizer.stabProj b).left x.left) →
    IsFinite (b.orbitMap x).left ∧ ∀ (L : LineBundle X.left), L.IsAmple →
      ((LineBundle.pullback (b.orbitMap x).left).obj L).IsAmple

end Langlands.GroupScheme

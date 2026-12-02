import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.AdicCompletion.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.RingTheory.IntegrallyClosed.Defs
import WeilConjectures.AlgebraicGeometry.Regular

/-! # Resolution of a normal surface with analytically normal singularities -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.AlgebraicGeometry

/-- The sufficient direction of Lipman's surface resolution criterion, for a normal integral
Noetherian scheme of dimension at most two. The singular points form a finite set and their
completed local rings are normal. -/
def NormalSurfaceResolutionStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] [IsNormal X],
    topologicalKrullDim X ≤ 2 →
    {x : X | ¬IsRegularLocalRing (X.presheaf.stalk x)}.Finite →
    (∀ x : X, ¬IsRegularLocalRing (X.presheaf.stalk x) →
      IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))) →
    ∃ (Y : Scheme.{u}) (r : Y ⟶ X), IsIntegral Y ∧ IsRegular Y ∧ IsProper r ∧ IsBirational r

end Langlands.AlgebraicGeometry

import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.GroupTheory.UniversalCentralExtension
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Universality of the pinned Steinberg projection in rank at least two

This is the rank-at-least-two case of Steinberg's *Lectures on Chevalley Groups*,
Chapter 7, Theorem 10, with the projection to the points of the pinned group.
-/

universe w u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory

/-- Over a field with more than four elements, the pinned Steinberg projection for a
split simply connected group with an indecomposable root system of rank at least two
is a universal central extension among extensions with middle group in `Type w`. -/
def PinnedHigherRankSteinbergUniversalStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G → p.base.cartanMatrix.IsIndecomposable → 2 ≤ p.base.support.card →
    (Infinite k ∨ 4 < Nat.card k) →
    ∀ {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k),
      IsUniversalCentralExtension.{w} (pinnedSteinbergProjection p M .atLeastTwo)

end Langlands.Covering.BrylinskiDeligne

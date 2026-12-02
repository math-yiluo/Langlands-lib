import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection
import Langlands.GroupScheme.SimplyConnected.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-! # Steinberg's presentation of the points of a pinned group in rank at least two

The projection defined on the signed Chevalley root generators is bijective after
imposing the multiplicativity of the torus words. This is the rank-at-least-two case
of Steinberg, *Lectures on Chevalley Groups*, Chapter 6, Theorem 8(b).
-/

universe u

open AlgebraicGeometry

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence

/-- For a split simply connected group with an indecomposable root system of rank at
least two, root additivity, the ordered Chevalley commutator relations and multiplicativity
of the torus words present the group of rational points over every field. The projection
is the one defined by evaluation and the pinned isomorphism of the Chevalley model. -/
def PinnedHigherRankSteinbergPresentationStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G → p.base.cartanMatrix.IsIndecomposable → 2 ≤ p.base.support.card →
    ∀ {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k),
      Function.Bijective (pinnedTorusDefectProjection p M .atLeastTwo)

end Langlands.Covering.BrylinskiDeligne

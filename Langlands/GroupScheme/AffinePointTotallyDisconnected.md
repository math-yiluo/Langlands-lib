# Points of an affine group scheme over a totally disconnected ring

Module `Langlands.GroupScheme.AffinePointTotallyDisconnected`.

## Results

* `Langlands.GroupScheme.affinePoints_totallyDisconnectedSpace`: let `G` be a group scheme over
  `Spec R` whose underlying scheme is affine, and `A` a commutative `R`-algebra with a topology in
  which `A` is totally disconnected. Then the points `G(A)` (`G.affinePoints A`), with the
  Library's topology `affinePointsTopologicalSpace`, form a totally disconnected space.
* `Langlands.Global.placeGroupPoints_totallyDisconnectedSpace`: for a number field `F`, a group
  scheme `G` over `Spec F` whose underlying scheme is affine, and a finite place `v` of `F`, the
  local points `G(F_v)` (`PlaceGroupPoints F G (.inr v)`) form a totally disconnected space.

Both are theorems, not global instances; a proof that needs total disconnectedness of `G(F_v)`
introduces it as a local instance.

## Proofs

The topology on `G(A)` is induced by the map `x ↦ (a ↦ a(x))` that evaluates every global regular
function `a ∈ Γ(G)` at `x`, and this map is a topological embedding into the product space
`Γ(G) → A` when `G` is affine (`isEmbedding_affinePointEvaluation`, with injectivity
`affinePointEvaluation_injective`). A product of totally disconnected spaces is totally
disconnected, and an injective continuous map into a totally disconnected space has totally
disconnected domain (Mathlib's `isTotallyDisconnected_of_image`), which gives the first theorem.

For the second, `F_v` (`FiniteCompletion F v`, the coefficient algebra `placeCompletion F (.inr v)`)
is a nonarchimedean local field for the valuative relation of its valuation
(`FiniteCompletion.isNonarchimedeanLocalField`), hence totally disconnected
(`Langlands.LocalFieldTopology.totallyDisconnectedSpace`), and the first theorem applies.

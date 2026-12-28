# Torus maps representing a multiple of a rational comparison, on Lie vectors

The module `Langlands.Endoscopy.Weighted.ToralChartMultiple` computes the
differential of a map of tori in toral charts.

Let `ψ : Isogeny A B` be a rational comparison of based root data, `T` and
`U` tori over `F` split over the separable closure `Ω`, with character charts
`e : A.X ≃ geometricCharacters T` and `d : B.X ≃ geometricCharacters U`, and
let `f : T ⟶ U` satisfy `RepresentsMultiple e d ψ.pull n f`: in the charts,
pulling back characters along `f` is `n` times the rational map `ψ.pull`.

`target_lift_multiple` states that the differential of `f` carries the tangent
vector `toralCoordinate.lift hs e X` realizing toral values `X` to the tangent
vector `toralCoordinate.lift hu d (n • toralTransport ψ Ω h X)`.

The proof compares coordinates (`toralCoordinate.ext`). By the chain rule
`toralCoordinate.target`, the coordinate of the image at `d y` is the
coordinate of the source at the pulled-back character, which is
`X (e.symm (pullback f (d y)))` by `toralCoordinate.lift_apply`. The hypothesis
on `f` says that this character of `A` corresponds under `ψ.pull` to `n • y`,
so `toralTransport_eval` identifies the value with
`toralTransport ψ Ω h X (n • y) = n • toralTransport ψ Ω h X y`.

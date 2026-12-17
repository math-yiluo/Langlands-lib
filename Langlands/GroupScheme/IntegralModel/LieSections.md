# Integral sections of the relative Lie scheme

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.7 and
Theorem 1.12.7, uses the adjoint action and the characteristic function
of the integral Lie algebra. The construction here describes its support
as a set of generic points for an arbitrary integral group model.

Let \(R\) be a domain with fraction field \(K\). Let `M` be an
[`IntegralModel`](../IntegralModel.md) of a group scheme \(G/K\), and let
`V` and `W` represent the [relative Lie functors](../Lie/RelativeVector.md)
of the model group and of \(G\), respectively. `lieGenericIso` identifies
the pullback of `V.X` with `W.X`. It uses the comparison for base change
to the generic fibre of the model followed by the comparison for the
specified isomorphism from that fibre to \(G\). Both comparisons come
from `relativeVectorBaseChange`. Their equivariance gives
`lieGenericIso_act` on arbitrary test schemes over \(K\).

`liePointMap` restricts a section of `V.X` to the generic point by the
pullback adjunction and then composes with this Lie scheme isomorphism.
Its image `integralLiePoints` is a subset of the \(K\)-points of `W.X`.
The map is injective. Cancelling the isomorphism and the adjunction gives
equality on the generic point. The fraction field map on spectra is
dominant, the domain spectrum is reduced, and the affine Lie scheme is
separated, so the sections agree.

The adjoint of a restricted group section under the pullback adjunction
is its composite with the projection from the generic test. By
`pullAction_apply` and naturality of the action, restriction of sections
commutes with the action. Composing with `lieGenericIso_act` gives
`liePointMap_act` for the integral group point map. Consequently an
integral group element carries integral Lie points to integral Lie points.
Applying this also to its inverse proves `act_mem_integralLiePoints_iff`.
These assertions concern the set of integral points and its invariance.
They do not require a topology on \(K\).

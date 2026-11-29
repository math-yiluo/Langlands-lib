# Geometric evaluation in the realization of Harris Weil orbits

Fix a connected locally Noetherian admissible CM base `S`, a positive
polarized action `X` over it and a Harris level `U`. Fix a reference
geometric point `s` of `S` and a `DiscreteActionRealization` `Q` of the
monodromy action of the étale fundamental group of `S` at `s` on the raw
Harris Weil orbits of `X` at `s`. All geometric points have algebraically
closed point fields.

`harrisWeilRawOrbitPath_monodromy` states that transport of raw orbits along
a path of fibre functors intertwines the monodromy actions at its two ends
through conjugation by the path.

`harrisWeilRawOrbitPointEquiv` identifies the morphisms over `S` from a
geometric point `t` into the realizing scheme `Q.over` with the raw orbits
at `t`. A path from `s` to `t` exists by `geometricPathExists`, which uses
that `S` is connected and locally Noetherian and that the point fields are
algebraically closed. The value is computed in the fibre at `s` through that
path and transported along it to `t`. Two paths differ by a loop at `s`.
The loop changes the value in the reference fibre and the path transport by
inverse operations, so the resulting orbit is independent of the path. This
is `harrisWeilRawOrbitPointEquiv_apply`.

Let `b : T ⟶ S` be a morphism from a connected locally Noetherian test, `a`
a geometric point of `T`, and `p` a path from `s` to the image of `a`. The
group `π₁(T, a)` maps to `π₁(S, b(a))` by `fundamentalGroupMap`. A raw orbit
at `b(a)` is called fixed at `a` when it is fixed by the image of this map.
`harrisWeilRawOrbitTestHom` sends such an orbit to a morphism `T ⟶ Q.over`
over `S`. It transports the orbit to `s` along the inverse of `p` and applies
the fixed-element comparison `testHomEquiv` of the realization.

`harrisWeilRawOrbitTestHom_eval` computes the geometric values of this
morphism. At a geometric point `z` of `T` and for a path `q` from `a` to `z`
in `T`, the value at `b(z)` is the given orbit transported along the
pushforward of `q` to `S`.

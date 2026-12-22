# Infinitesimal characters on ordinary Hecke fibres

For an adapted frame `hY`, `hY.signedValue ν` evaluates the infinitesimal
character \(\nu\) on the central signed sum of squares of the frame. This
specialization of the centre action in `Selection` links the selection
condition in `HeckeDiscrete.parts` with the scalar hypothesis in
`HeckeDetection`.

`HeckeDiscrete.atInfinity` takes the twist and the spectral norms at the
initial set of excluded places. Under `CommonNorms` they agree as a
dependent pair with those at every larger level. Thus every isotypic part
in the fibre of radius \(t\) belongs to a selection whose infinitesimal
character has imaginary size \(t\) in this one model. This reasoning uses
only the first component of the joint fibre condition, so the map on
unramified families can be arbitrary.

`signedAction_of_selected` uses `part_model` to identify the isotypic
part of the chosen irreducible copy. The selection criterion
`isotypicPart_mem_selectedParts_iff` then gives the infinitesimal character
on that very copy. Evaluating at the signed sum gives the asserted scalar
action. Hence a common lower bound for the real parts of `signedValue` at
radius \(t\) implies `HasSignedBound` on the entire fibre.

For a counted spectrum built with the norm-one projection of the frame,
`sameEllipticOperator_of_projection` applies `ellipticVector_normOne`.
The action precomposed with the projection equals the original action by
`canonical_action_projection`. This proves equality of the strong
operators on the smooth domain. Combining these results with
`hasSpectralBound_of_signed` yields `hasSpectralBound_of_radius` at every
Hecke bound. The counted spectrum and the numerical lower bound for
infinitesimal characters are hypotheses of this result.

# Local-field arcs centered on closed points

`exists_functionField_fractionRing_of_ringKrullDim_eq_one` equips the
fraction field of a one-dimensional finite-type domain over a field `E`
with a compatible finite extension of `RatFunc E`. The Library's
`exists_transcendental_finiteDimensional` applies Noether normalization to
choose a transcendental parameter whose simple intermediate field has
finite degree in the fraction field. `RatFunc.algEquivOfTranscendental`
identifies that intermediate field with `RatFunc E` over `E`. Finiteness
then passes up the resulting tower.

`exists_localFieldArc_of_mem_closure_range` starts with a closed point
in the boundary of the image of a quasi-compact, locally finite-type
morphism to an affine scheme of finite type over a finite field.
Chevalley's theorem gives a constructible image. A point of that
image specializes to the chosen center. The noetherian valuative
criterion's coheight-one construction gives a generization in the image
whose closure has dimension one, by the dimension formula at the center.

The generic fibre over this curve has a closed point with residue field
finite over the curve's function field. The discrete valuation ring
dominating the local ring of the center gives a place of this finite
extension. Its completion is a nonarchimedean local field.
The residue comparison identifies the inverse image of the maximal ideal
of the completed integers with the original center. The integer map
into the completion agrees with the field embedding after coercion,
so the generic lift extends by composition with that embedding.

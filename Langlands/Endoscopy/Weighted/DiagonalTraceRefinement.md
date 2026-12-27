# Refinement of the diagonal trace at a Levi cut

Let $C$ be Levi cuts of a root induction and $H$ a proof of the centre
conditions `C.Centers`. For a cut $L$, `H.traceRefinement L` uses the
identity component of $C.Z(L)$ as the subgroup dividing the parameters.
Here $C.Z(L)$ is the fixed original centre for the roots at $L$.

To check that this is a refinement, first express any fixed centre as
the annihilator of the kernel of `corootProject`. Its neutral subgroup
is the annihilator of the saturation. This has finite index in the
centre by `isFiniteRelIndex_latticeSaturation` and `annihilatorQuotient`.
Moreover, adding roots increases the span of the projected coroots,
hence also the saturated kernel, so it shrinks the neutral subgroup.
Since the roots at $L$ contain the original Levi roots, the refining
subgroup is contained in `neutral` of any finite diagonal lift $U$ by
`neutral_original`.

Given a nonzero complex scale $c$, a function on twists and a function
on refined elliptic parameters, `U.traceData` combines them with this
refinement and `U.traceCenters`. `traceData_atTwist_iff` rewrites
membership in the twist fibre as equality of degree-zero characters by
`twistCharacter_eq_iff`. `traceData_originalCount_iff` rewrites the
original count condition using `neutral_index`. For every twist it
requires the supplied first function to have value
$$
c q^{d\,|C.\mathrm{roots}(L)|}J/|\ker(\mathrm{globalDegree})|.
$$
The construction leaves the two trace functions and the scale as inputs.

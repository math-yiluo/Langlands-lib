# Integral realizations of prescribed field pinnings

Let \(p\) be a split pinning of a group \(G\) over a field \(K\), and let
\(R\) be a commutative ring with a map to \(K\).
`SplitPinning.nonempty_integralRealization` constructs a split reductive group
over the integers with a pinning whose extension through \(R\) to \(K\) is
isomorphic to \(p\) as a pinned group. The construction is a consequence of
[integral Chevalley existence](../ChevalleyIntegral/Existence.md) and the
[pinned isomorphism theorem over a field](../Reductive/PinnedIsomorphismProof.md).

## From affine models to field pinnings

For an `AffinePinnedModel` \(M\), `AffinePinnedModel.fieldPinning` uses the
coordinate split torus of the field fibre. It transports the base of the root
datum by `CoordinateRootDatum.fieldRealizationEquiv`. The indices stay fixed
under this equivalence, so `fieldBasis_mem_iff` identifies the two supports.
The Lie weight space defined by a tuple of exponents equals the weight space
defined by the corresponding character. Thus the scalar extension of each
chosen trivialization gives the required field trivialization. In particular
`fieldPinning_rootVector` identifies the simple root vectors without a change
of scale.

## Matching the prescribed pinning

`SplitPinning.IntegralRealization` records the affine pinned model, a ring
isomorphism from its base ring to \(\mathbb Z\), the algebra structure on
\(R\), and the pinned isomorphism on the field fibre. To construct one, apply
`chevalleyIntegralExistence` to the reduced root datum of \(p\). The resulting
torus is maximal on all field fibres. Over the lifted integers, a principal
ideal domain, `pidRootWeightSpace_nonempty_linearEquiv` gives trivializations
of the root lines. Choose such trivializations on the simple roots for the
transported base. This gives an affine pinned model \(M\).

The scalar extension of \(M\) to \(R\) has the same coordinate root datum and
base. Composing the initial root datum equivalence with field realization and
inverting gives a based equivalence from the field pinning to \(p\).
`SplitPinning.nonempty_fieldPinning_iso` lifts this equivalence by
`pinnedIsomorphism`.

If \(R\) is a domain with fraction field \(K\), `IntegralRealization.model`
uses the underlying group isomorphism as the generic fibre identification.
Reductivity follows from base change, giving
`SplitPinning.exists_reductive_integralModel`. When \(K\) is a splitting
extension of a smaller field, stability of the integral points under the
Galois action of that extension is a separate condition.

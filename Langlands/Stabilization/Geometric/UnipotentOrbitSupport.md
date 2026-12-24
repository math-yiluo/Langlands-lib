# A common finite support for the two Levi enumerations

The comparison in J. Arthur, *A stable trace formula I. General
expansions*, §10, pp. 139–140, uses sums over stable indices as
well as over Levi and extension classes. This module derives the
finite restriction used by `OrbitSources` from the support of the
original product sum.

For each of the finitely many classes $b$ of Levi data, allow an
arbitrary set $I_b$ of orbits of stable labels. The indices within
one such orbit still include the transported copies and Weyl or
outer orbit coordinates of `LeviOrbitFamily`. `SourceGeometry`
assumes embeddings of these unrestricted families into the source
indices of the group and its flags. It also requires the order and
weight identities and stable label changes on the embedded indices.

A mark $(b,i)$ is active when the marked product has nonzero stable
coefficient. `representative` injects the active marks into the finite
type of product terms. Indeed, equality of realized products implies
equality of their source indices, and the unrestricted embedding then
identifies the marks. `activeFamily` obtains a finite enumeration from
this injection. `sources` restricts both embeddings to that enumeration,
keeping the same overgroups and orbit coordinates.

Assuming the coefficient recursion, `omitted_product` and `omitted_flag`
identify omission of a realized term with failure of its index to lie in
the corresponding unrestricted range. In one direction, equality of
realizations identifies the source indices. Conversely, an unrestricted
preimage of the nonzero source has active mark, since the change of
stable labels preserves the coefficient. It therefore also gives a
preimage after restriction. When all sources are stable, `Sources.equiv`
for products and `Sources.exists_flagIndex` for flags give realizations
of all occurrences. The latter follows by restricting the product
equivalence to residual indices in each overgroup. These results locate
the omitted terms without asserting their vanishing.

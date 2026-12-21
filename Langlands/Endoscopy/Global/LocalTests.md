# Equivariant local tests and the spherical unit

Arthur, *A stable trace formula I*, §1, pp. 13–14, fixes a central induced
torus and a character, uses inverse equivariance for tests and specifies the
unit away from a finite set. In §4, pp. 57–62, the transfer uses an auxiliary
group and a corresponding central character. `LocalTestData` implements the
local factors of this convention. The group of central parameters can be
different on the two sides. In particular it can be the group of points of
the inverse image of the central torus. Only its homomorphisms into the
centres and its character are used here.

`source` uses the local components of a `GlobalKGroup`, the embeddings of a
`GlobalCentralTorus` and `Character.localCharacter` from
[CentralCharacter](../../Stabilization/Geometric/CentralCharacter.md). The
centrality proof evaluates scheme centrality at the identity test scheme.
A singleton family of components suffices for a connected group. The chosen
compact subgroups are required to be maximal at infinity.

`Test` is the product of the subspaces `componentTests` over the finite set
of components. On each actual group of points the conditions are

* smoothness, with two-sided compact finiteness at infinity,
* \(f(zx)=\chi(z)^{-1} f(x)\), and
* containment of the nonzero locus in \(ZL\) for some compact \(L\).

Here smoothness means local constancy at a finite place. At infinity use
[plot smoothness](../../GroupScheme/AffinePointSmoothFunctions.md), passing
from sections to coefficient points and composing the regular coordinates
with the chosen embedding of the completion in \(\mathbb C\). The plots and
derivatives are real, including at a complex place. `biFinite` puts all
left and right translates together in a finite dimensional subspace. The
sum of two such subspaces and the union of two compact bounds give the
corresponding conditions for a sum of functions. The support convention
also occurs in [AuxiliaryData](../../Stabilization/Conventions/AuxiliaryData.md).
These local spaces precede the global height restriction of §1. The
construction makes no assertion that finite sums of products of individual
smooth archimedean tests exhaust the joint smooth space.

`IsUnitTest` prescribes value one on the level and zero off \(ZK\).
`unit_value` gives \(u(kz)=\chi(z)^{-1}\) and `unit_unique` follows by
translating any point of \(ZK\) into \(K\). Existence forces triviality
of the character on the preimage of \(K\). Conversely, `unitTest` at a
finite place with `OpenLevel` and `Unramified` chooses \(z\) carrying
\(x\) into \(K\) and takes the value \(\chi(z)\), or zero when no such
\(z\) exists. Two choices differ by an element mapping into \(K\), hence
give the same value. Right invariance under \(K\) proves local constancy,
and \(K\) itself is a compact bound. `Hyperspecial` separately asks for a
reductive integral model with the prescribed integral points on each
component. Volume one for the level is a normalization of the measure and
is independent of this specification of the function.

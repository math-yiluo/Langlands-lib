# Common domains for compact-finite Kazhdan–Patterson sections

`Langlands.KazhdanPatterson.KPCoverKFiniteSectionsStatement` uses the number field, cover,
rational splitting, local topologies, injective central character and covolume-one measure
of [the KP instance](KPCoverEisensteinInstance.md). It restricts the four clauses of
`KPCoverSmoothSectionsStatement` to the space

\[
 S(\omega)=\{f\in\mathcal F_0(\omega)\mid f\text{ is finite under the preimage of }K_\infty\}.
\]

Here finiteness means that the right translates span a finite-dimensional complex vector
space, encoded by `IsInfiniteSubgroupFinite` with `kpCoverProjection` and
`kpArchimedeanCompact`. The finite level can vary with the section. The following clauses
are in the `WeilHilbertSymbol` namespace.

1. `KPCoverKFiniteEisensteinMeromorphicContinuation` gives a family agreeing with the flat
   Eisenstein series for sufficiently regular parameters. For fixed inducing data there is
   one holomorphy domain for every section in $S(\omega)$ and every evaluation point.
   For every admissible choice of representation and differential data, the continuation
   also has the local Fréchet description `IsKPFrechetMeromorphic`, with smooth,
   center-finite values of moderate growth at the regular points of the local representatives.
2. `KPCoverKFiniteIntertwiningMeromorphicContinuation` gives a common domain for the
   intertwining family for fixed inducing data, permutation $w$ and conjugate character
   $\omega_1$. On it the values belong to $S(\omega_1)$. The defining agreement with the
   integral uses the height factor at `kpWeylParameter w ν`.
3. `KPCoverKFiniteFunctionalEquation` asserts
   $E_P(f,\nu)=E_Q(M(w,\nu)f,w\nu)$ for any continuations as specified, on
   $D_P\cap D_M$ with $w\nu\in D_Q$. The second Eisenstein family is required on all of
   $S(\omega_1)$ with a single domain $D_Q$.
4. `KPCoverKFiniteRootHyperplaneSingularities` asserts `IsKPRootHyperplaneBounded` for
   every pointwise meromorphic continuation of either family through a section in
   $S(\omega)$. The finite list of roots and the exponent may depend on the section and
   the center of the neighborhood.

## Origin

The data and section model come from Kazhdan and Patterson, *Metaplectic forms*, §II.1,
pp. 107–111. The model for the four conclusions is Bernstein and Lapid, *On the meromorphic
continuation of Eisenstein series*, Theorem 2.3 (1), (3), (4), (6), p. 191, with the
Fréchet form in the corollary of §8.6, p. 226. Their theorem concerns linear groups.
The common domains in this derived covering statement are motivated by
`CoverTorusCommonDomainStatementFor` applied to the standard Borel. The finite expansion
in `KPCoverEisensteinInstanceStatement` gives further control of the intertwiner values,
but its coefficient domain can depend on the individual section. This file states the
common-domain result.

# Separating finite places in the full cuspidal realization

For a cuspidal operator realization $T$, its restriction to finite adeles
retains the entire multiplicity space of its irreducible finite factor.
In particular, `hasFiniteSliceSpan_whole` shows that the defining product
span of any two-block section puts its compact slices in the product span
for the two whole restrictions, using the dual realization on the second
block. This uses `finiteEquiv` on each factor.

For a spectral presentation $D$ with irreducible admissible local components
and a finite set $S$ of finite places, `fullSemilocalEquiv` identifies

$$
\left(\bigotimes_{v\in S}D_v\right)\otimes
\left(D^{S}\otimes M_T\right)
\quad\text{with}\quad T|_{G(\mathbb A_f)}.
$$

Here $D^S$ is the complementary restricted tensor product and $M_T$ is
`T.finiteInfiniteDecomposition.InfiniteSpace`. The construction uses
`semilocalEquiv` from `CuspidalPairEisensteinPadicSemilocalSection` to
assemble the prescribed finite slice. Then `finiteSliceEquiv` from
`CuspidalPresentationTensorDecomposition` identifies it with the actual
irreducible finite factor. Evaluation on the multiplicity space recovers
all of $T$ by `CuspidalFiniteInfiniteDecomposition`. The local action in
`fullSemilocalEquiv_comp_slot` follows on pure tensors by the intertwining
identities for these maps and for each element of $M_T$.

For two such presentations on the same set $S$, `fullSeparationEquiv`
groups the two local factors at each place together, leaving both
multiplicity spaces in the complementary tensor. Applying `regroupEquiv_map`
to the two one-block identities proves `fullSeparationEquiv_action` for
the local Levi action. No identification of a single finite slice with the
whole restriction is assumed.

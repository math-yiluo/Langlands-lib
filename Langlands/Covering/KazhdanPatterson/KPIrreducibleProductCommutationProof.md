# Reversal of an irreducible genuine product

`kpIrreducibleProductCommutation` proves
`KPIrreducibleProductCommutationStatement`. For genuine factors on the
blocks of a nonempty shape, if the normalized product is irreducible, it is
isomorphic to the product with the order of the blocks reversed and with the
same central character.

The proof applies `kpIrreducibleProductCommutation_of_inputs`.
`kpOppositeGenericIntertwiner` supplies nonzero maps from the opposite to
the standard induction away from finitely many parameters of a real
unramified twist. The reduction chooses one compact open subgroup for which
infinitely many such maps are nonzero on fixed vectors.
`kpOppositeHeckeSpecialization` then supplies a nonzero map of the fixed
spaces at the trivial twist commuting with the compressed actions.
`kpOppositeFixedDimension` gives equal finite dimensions on a cofinal family
of compact open subgroups. The fixed-vector comparison identifies the two
inductions under the irreducibility hypothesis. Conjugation by a lift of the
block reversal matrix identifies the reversed product with the opposite
induction, using uniqueness of the metaplectic tensor product.

The comparison uses fixed-vector dimensions to obtain the irreducible
consequence of the Jordan–Hölder comparison in Kaplan–Lapid–Zou. The
[induction comparison](KPOppositeInductionComparison.md) describes the
intermediate isomorphisms and their relation to the source.

## Source

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over a
  non-archimedean local field*, Representation Theory 27 (2023), §5.2,
  (5.2), Proposition 5.2(3) and (5), and Corollary 5.5.
  [Journal article](https://doi.org/10.1090/ert/659)

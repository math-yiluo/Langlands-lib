# Irreducibility of empty and one-factor products

`kpNormalizedInductionOneBlockIso` compares normalized induction for the shape of the
full root set with the original inducing representation. It pulls both representations
back to the covered standard Levi for the full root set and composes
`kpNormalizedInductionShapeIso` with `kpLeviInduction_identityIso`.

`IsKPInducedProduct.isIrreducible_of_length_eq_one` proves irreducibility of a genuine
product with a one-block shape. The sole block has size equal to the ambient rank, so
the shape corresponds to the full root set. Under the whole-Levi identification,
normalized induction is the identity on the irreducible inducing tensor product. The
proof uses `kpNormalizedInductionOneBlockIso` and
preservation of irreducibility under pullback along a continuous group isomorphism.

`KPMultisegmentOrdering.IsProductOf.isIrreducible_of_length_le_one` applies the one-block
result to a single segment. In the empty case, `IsProductOf` specifies a one-dimensional
carrier, which is irreducible. The result holds for any choice of segment
representations and in particular for the choices of socles and cosocles.
`KPMultisegmentOrdering.IsProductOf.isIrreducible_of_rank_zero` uses the sum of the
segment degrees to exclude nonempty enumerations at rank zero.

These are the empty and one-factor cases of irreducibility of the products of segment
representations in Kaplan, Lapid and Zou, proof of Theorem 7.5. The one-factor argument
uses the one-block case of normalized induction in their §5.2.

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of
  metaplectic covers of the general linear group over a non-archimedean local field*,
  Represent. Theory 27 (2023), §5.2 and p. 1084. [DOI](https://doi.org/10.1090/ert/659)

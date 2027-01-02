# Rational powers for the linear norm

The principal descent argument for the co-tempered identities in AGIKMS, §5.4,
Theorem 5.4.1 (pp. 102–103), needs the support comparison on the same
chambers as the central translations. This is an internal construction for
the case of a linear Weyl group with two geometric projections, as in the
unitary case. It uses the criteria in `LocalPrincipalLinearNorm` and
`LocalPrincipalMatrixRays`.

`LinearNorm.RationalMatrices` records two topological field embeddings,
a unit with common image π, a formula for both ambient matrices on rational
points, and the descent condition at π. The formula uses the product with
the twist on the twisted side and the original point on the ordinary side.
`RationalMatrices.powers` restricts it to the Levi by base change of the
twisted inclusion. The right action in the descent chart intertwines the
twists. For a block of weight w, the unit raised to w on the twisted side
contributes twice to the product. The ordinary unit is raised directly to
2w. Both yield the factor π raised to 2w in every projection.

`geometric` proves geometricity at every positive power of a contracting
scale by retaining the same Galois witnesses and applying `matrixChamber`.
`Ambient` specifies diagonal displays and permutation representatives on the
ambient torus, with agreement of norms up to permutation. For a nonempty
subsingleton set of orientations, `Ambient.incidence` uses
`LinearNormChambersStatement` as a hypothesis and `PinnedChambers.ofModels`
to deduce pinned incidence at these powers. It assumes the Levi models and
matrix and torus data. It does not establish their existence for a given
unitary group.

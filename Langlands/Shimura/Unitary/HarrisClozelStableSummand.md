# Locating the stable summand in a trace decomposition

`IsUniqueClosedCopy T` says that $T$ is closed irreducible in the
canonical quotient representation and equals every closed irreducible
subrepresentation isometrically equivalent to it. Under this hypothesis
`TraceSpectrum.exists_subrep_eq` identifies $T$ with an actual member of
any `TraceSpectrum` decomposition for the group.

For the division group of the unitary datum, the two-place division
hypothesis and supercuspidal transfer at the first place give this
uniqueness for a closed irreducible summand. If the class of a unique
copy is stable under the adelic involution, `twistImage_eq_of_uniqueClosedCopy`
shows that the canonical twist operator preserves its underlying subspace
and maps it onto itself.

## Origin and proof

Apply `unitarySchurHilbertSum` to the canonical bounded action. It gives
a linear isometric equivalence with a summand of the Hilbert sum.
Its intertwining identity gives an equivalence of subrepresentations,
so uniqueness yields equality. For the division group the required
uniqueness follows from `divisionAlgebraSupercuspidalMultiplicityOne`
using the dimension and centrality of the unitary datum.

The canonical twist intertwines right translations by $g$ and by
$\theta(g)$. As $\theta^2=1$, the twist restricts to an isometric
equivalence from the twisted representation to the image subspace,
which is closed irreducible by `isClosedIrreducible_mapIsometry`.
Compose with the inverse of the equivalence from stability and apply
uniqueness to the resulting copy.

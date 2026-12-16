# Lifting a decomposition from a zero Levi

`ParabolicPair.HasCayleyDecomposition` is the conclusion of
`DiscreteSeriesInductionCayleyDecompositionStatement` for a fixed inducing
datum. It asks for a unitary induction and an orthogonal Hilbert sum of
irreducible normalized inductions from basic data with imaginary exponents.
Each coefficient is an irreducible discrete series or has a nonzero limit
constituent with the singular coroot lattice obstructions. The coefficient
spaces have the same universe as the original coefficient.

For full real points, `isFineBasicData_iff_basic_and_singularCorootData`
identifies the coefficient condition together with basicness as fine basic
data. In the limit case this uses
`isFineLimit_iff_nondegenerateLimit_and_singularCorootData`, which retains the
Cartan and parameter of the constituent in the lattice condition.
`hasCayleyDecomposition_of_fine` then reindexes a finite family by `Fin`.

If the original unitary discrete series datum has irreducible induction, a
single summand suffices. The same conclusion follows from a commutant of
dimension at most one. In the latter case `OrthogonalSumCommutant` proves
finite dimensionality before `HilbertCommutantCount` is applied to the
identity embedding. The full real points hypothesis gives inner type, so
imaginary induction preserves unitarity in both cases.

`hasCayleyDecomposition_of_zeroLeviParabolic` implements the dimension
argument in the transformed induction of Shelstad (1983), §3.7. Let $S$ be
the original pair and $P$ the outer cuspidal pair. Assume the split part of
$P$ lies in that of $S$ and the regular element of $P$ lies in the closed
positive chamber for $S$. For an irreducible unitary coefficient and
imaginary exponent on $S$, assume the inner induction on the zero Levi of
$P$ splits into a finite orthogonal sum of discrete series or unitary fine
limits. Assume also that the dimension of the original commutant is at most
the number of these summands.

The commutant is finite dimensional by the same argument as above.
`ParabolicLeviRestrictionInduction` lifts the sum by induction in stages and
uses the bound to prove irreducibility of each lift. Each new exponent is
the restriction of the original one to the split part of $P$, hence is
imaginary. The fine basic data criterion gives the required decomposition.
The choice of $P$, the inner decomposition and the numerical bound are
hypotheses of this reduction.

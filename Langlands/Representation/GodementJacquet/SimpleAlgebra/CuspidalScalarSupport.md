# Compact scalar support of cuspidal coefficients

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.CuspidalScalarSupport`
proves compact support modulo scalars for the bi-smooth coefficients of an
absolutely cuspidal representation of `Bˣ`. Here `B` is a finite-dimensional
simple algebra over a finite extension of `ℚ_p`, with its module topology.
It also proves a compact cutoff lemma for general finite-dimensional algebras
with their module topology over a Hausdorff topological field.

## Scalar support

`algebraScalarUnit` sends each field unit to its image in the center of the
algebra unit group. Schur's lemma for irreducible admissible representations
gives a common scalar character for all the coefficients, including linear
combinations. The theorem `exists_compact_scalarSupport` uses such covariance
and constructs a compact set of units whose scalar translates cover the
nonzero values of the coefficient on the group.

In coordinates on the algebra, the shell of vectors with all coordinates of
absolute value at most one and at least one of absolute value one is compact.
Every nonzero vector can be scaled into it by dividing by a coordinate
of maximal absolute value. The intersection of the shell with the topological
support of the extended coefficient lies in the units, by neighborhood
vanishing at nonzero singular elements. It gives the required compact set in
the unit group because the unit inclusion is an open embedding and scalar
covariance preserves nonvanishing. Inverting the compact set gives the
corresponding cover for the inverse coefficient.

## Compact cutoff

For compact sets `C ⊆ Bˣ` and `S ⊆ B` with `0 ∉ S`, any `x ∈ S` that equals
`a k` with `k ∈ C` has `a = l(x k⁻¹)` for a fixed linear form `l` with
`l(1) = 1`. The pairs satisfying `x = l(x k⁻¹) k` form a closed subset
of `S × C`. The recovered scalar is nonzero there, so their image under
scalar multiplication is a compact subset of `Bˣ`. In particular a
Schwartz–Bruhat test vanishing at zero cuts a coefficient with compact
scalar support down to compact support on the group.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, Proposition 5.1(1), printed pp. 56–58, prove
compact support modulo the center using Jacquet vanishing. Their rationality
argument on printed p. 70 integrates over finitely many central families.
The shell argument here uses the local vanishing theorem
`eventually_simpleCoefficient_eq_zero`. The compact cutoff extends the
scalar recovery argument of `CentralCompactSupport` from matrices to
finite-dimensional algebras.

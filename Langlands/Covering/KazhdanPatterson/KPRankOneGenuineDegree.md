# Genuine representations with prescribed central character in rank one

Let $E$ be a nonarchimedean local field, $m$ a natural number nonzero in $E$,
and $G$ a central extension given by a cocycle on $\mathrm{GL}_1(E)$ with
coefficients in $\mu_m(E)$ and local splitting data. Fix a faithful complex
character of the coefficients. `KPRankOneGenuineDegreeStatement` asserts that
each character of $Z(G)$ with open kernel restricting to this character occurs
as the scalar action on a smooth genuine irreducible complex representation $V$
with finite dimension satisfying
$$
(\dim V)^2 = [G:Z(G)].
$$

This is the rank-one application of the Library's Heisenberg theory to the
representation required for character lifting. It does not require the cocycle
to have a particular formula.

## Proof

`IsHeisenbergType.exists_smoothRep_finrank_sq` first works with an arbitrary
Hausdorff nonarchimedean group of Heisenberg type. The centre is closed and
has finite index, hence is open. Choose a Lagrangian subgroup by
`exists_isLagrangian`. Use `exists_extension_isOpen_ker` to extend the central
character to it while keeping the kernel open. Faithfulness on the coefficient
subgroup is preserved. The coinduced representation is smooth and irreducible by
`isSmooth_coind_lagrangian` and `isIrreducible_stoneVonNeumannRepresentation`,
and its central action is the prescribed one. By the finite-index coinduction
formula `BushnellKutzko.finrank_coind_of_finiteIndex` its dimension is the
Lagrangian index. The square of this index is the central index by
`index_center_eq_sq`.

`isHeisenbergType_rankOne` takes the coefficient image as the finite cyclic
central subgroup containing all commutators, since the base group is abelian.
The determinant of the projection modulo $m$-th powers has finite image by
`GaloisCohomology.Local.finite_quotient_range_powMonoidHom`. Its kernel is
central because each such element differs from a scalar power lift by an element
of the projection kernel. This gives the required finite central index.
`kpRankOneGenuineDegree` uses the topology from the splitting data and applies
the general construction. The restriction of the central action to the
coefficients gives genuineness.

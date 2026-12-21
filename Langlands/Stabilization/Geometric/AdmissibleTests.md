# Admissible supports and basis elements

Arthur, *A stable trace formula I. General expansions*, §1, pp. 15–17,
defines admissibility first for coefficient vectors, then for sets of points,
tests and distributions. The elliptic expansion (2.7) on p. 30 and the
comparisons in §7, pp. 94–96, use these restrictions.

`GlobalKGroup.weylTuple` evaluates the characteristic polynomial of
$\operatorname{Ad}(x_v)-1$ in the component of $x_v$ and transports its
coefficients along `AtPlace.equiv` to the completion at $v$. For a set of
points `AdmissibleSet` tests the image of the whole set under this tuple
map. Thus $S$ contains the archimedean places, the zero tuple is excluded,
and every polynomial over $F$ in the image after localization whose
coefficients are integral outside $S$ has lowest nonzero coefficient a
unit outside $S$. The definition works on the disjoint union of products
of local components and uses `Admissibility` for the coefficient condition.

`GeometricTests.adm` is the submodule of the given test space whose
topological supports are admissible. The coefficient condition passes to
subsets and binary unions. The closure of the nonzero locus of a sum is
contained in the union of the two closures, and scalar multiplication can
only shrink this closure. Taking images preserves both bounds. The empty
support of the zero test is admissible by the archimedean condition on
the test space.

`admissibleΓ` tests the semisimple class attached to an invariant basis
vector. For an extended endoscopic vector `semisimplePart` takes the union
of the classes of invariant basis vectors with nonzero transfer coordinate.
This is the coordinate description of the semisimple part for bases adapted
to the direct sum by semisimple classes. `admissibleΔE` tests that union.
By monotonicity, every index in the transfer row of an admissible vector is
admissible.

The support conditions do not impose any extra good-place, central
factorization or transfer hypotheses. These enter when applying the
elliptic expansion.

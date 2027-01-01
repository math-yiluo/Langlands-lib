# The same lattice on the Springer fibre and its Picard group

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), Proposition 4.15.1, p. 85, first takes a lattice
quotient of each local factor, then uses the remaining group action.
This module derives the simultaneous quotient data and the comparison
on geometric points from the twisted local quotient statement. It treats
one disc at a time over a finite field $k$.

For an action of a commutative group functor $P$ on a functor $F$,
`SpringerReductions` records ind-scheme presentations of finite type
at each stage, with projective stages for $F$, and the corresponding
reductions. The reduction $G$ of $P$ carries a commutative group
structure. The reduction $X$ of $F$ is separated and its points compute
$F$ on reduced algebras. `SpringerLattice` adds a scheme action, its
comparison with the functor action on affine tests, finite generation
of the geometric component group and quasi-compact geometric stabilizers.
The pair $G\to Q$, $X\to Y$ represents the two quotients by one discrete
subgroup, with $Q$ of finite type and $Y$ proper and reduced.

`twistedSpringerLattice` takes a twisted Kostant pair in good
characteristic and a disc over $k$ with parameter in the regular open
on the puncture. It assumes `Local.TwistedSpringerQuotientStatement`.
That statement supplies a proper quotient together with a component
lattice. Applying `Counting.latticeGroupExistence` to this particular
lattice gives the finite-type group quotient. A separate existence
assertion for some pair of finite-type quotients would leave open
whether the space quotient in that pair is proper.

The following consequences use the resulting data.

* `smooth_group` uses the reducedness and local finite type of $G$ over
  the perfect field $k$. The étale surjection to $Q$ gives `smooth` by
  descent of smoothness for a surjective flat group homomorphism.
* Given $f:G\to E$ with $E$ commutative of finite type, `refine` takes
  the finite-index sublattice cut out by $f$. The comparison maps are
  finite étale. `geometry` gives a smooth refined group and a proper
  reduced refined space after every field extension. For reducedness it
  uses geometric reducedness over a perfect field.
* `picard` and `springer` invert the point bijections on reduced algebras.
  `equivariant` checks the action in those coordinates. Over an algebraically
  closed extension $K$, `geometricQuotient` applies the refined kernel
  torsor construction to these coordinates. It takes a rigidified
  representation $W$ for a smooth commutative group at a marked parameter
  and a homomorphism $j:E_K\to W.\mathrm{group}$. By
  `geometricQuotient_glue`, gluing the projected class of $g\in P(K)$
  gives the result of applying $f$ to its representative in $G(K)$,
  lifting to the base change and applying $j$.

Affineness of the residual group, a choice of $f$ computing the actual
glued torsors, and the passage from individual discs to the global
comparison require further inputs.

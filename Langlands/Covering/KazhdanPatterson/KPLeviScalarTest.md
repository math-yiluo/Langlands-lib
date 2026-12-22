# A scalar test for genuine spherical coefficients on a Levi

For an action by continuous linear maps, `ScalarOnFixedPairs π K g` means
that $\langle y,\pi(g)x\rangle=b\langle y,x\rangle$ with the same scalar
$b$ for every pair of $K$-fixed vectors $x,y$. The scalar may depend on $g$.

`ScalarOnFixedPairs.of_levi_power` concerns a genuine unitary action of a
covered Levi with the block model and torus law specified in the theorem.
The pairing is the tame Hilbert symbol or its inverse, the integral splitting
is normalized, and the ambient rank is greater than one and satisfies
Mezo's Assumption One. For $K$ the intersection with the split integral level,
it suffices to check the identity on elements of the blockwise
determinant-power subgroup, keeping the same $K$-fixed vectors.

The argument uses the commutator formula in `BlockScalarCommutator`.
`exists_level_commutator` replaces the model lift of a single integral
block scalar by a lift in $K$. The two projections coincide and commute
with the projection of the given Levi element, so the commutators agree.
If $\langle y,\pi(g)x\rangle$ is nonzero, conjugating $g$ by this lift
preserves the coefficient by unitarity. Hence the commutator acts by the
scalar one. Faithfulness of the genuine character gives the tests in
`KPBlockUnitSupport.of_fixed_pair`.

When a test fails all the fixed-pair coefficients vanish, giving the common
scalar zero. When all pass, `KPBlockUnitSupport.correct` puts $g$ into the
power subgroup by right translation by a member of $K$. The new element
acts identically to $g$ on each fixed vector, so its scalar works for $g$.

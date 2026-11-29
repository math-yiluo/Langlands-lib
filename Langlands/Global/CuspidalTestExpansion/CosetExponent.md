# Exponent expansion of a rational coset sum

Let \(P_{J_1}\subseteq P_J\) be in a standard parabolic family over a number
field, with the inner parabolic presentation `NestedLeviParabolic` in
the Levi \(M_J\). Suppose \(U\) is a finite sum of functions on \(G(\mathbb A)\)
with polynomial orbits of degree at most \(k\) along \(A_{J_1}^+\). The
labels of the summands can repeat. Assume \(U\) is left
\(P_{J_1}(F)\)-invariant and its series over \(P_{J_1}(F)\backslash P_J(F)\)
is absolutely summable at every base point.

`rationalCosetSumExponentExpansion` proves
`RationalCosetSumExponentExpansionStatement`. The sum has an expansion
indexed by the original finite set, with each raw label restricted to
\(A_J\) by `nestedExponentRestrict` and with the same degree bound \(k\).

For each coset the proof chooses a Levi representative. Left invariance
of \(U\) identifies its values at the original coset representative and the
chosen one. The actual left shifts along \(A_J^+\) commute with these
Levi points, so absolute summability of \(U\) at every base point gives
summability of each positive split translate of \(U\). The triangle inequality
and homogeneity extend this to their complex span.

After restricting the polynomial orbits to \(A_J^+\), the proof groups
terms with equal restricted labels. The generalized exponent projection
`mem_translateSpan_of_sum` places each grouped function in the span of
translates of \(U\). Each of its Levi translates has a polynomial orbit
of the same label. For each base point, logarithmic coordinates identify
positive split points with the full real logarithm space. The summability
of the grouped function at shifted base points gives pointwise summability
of the corresponding orbit polynomials. Their sum lies in the same
finite-dimensional polynomial space, which is closed in the topology of
pointwise convergence. The proof interchanges the finite sum over grouped
labels with the convergent coset series. It divides each grouped result
equally among the original indices of that label to restore the original
index set.

This is the rational summation step for the exponent inclusion in Lapid,
*On the asymptotic inner product of truncated Eisenstein series*,
Proposition 4 and (13), printed pp. 321–322. Bernstein–Lapid,
*On the meromorphic continuation of Eisenstein series*, (6.17) and its
proof, printed pp. 208–209, give the rational coset series following the
intertwining integral. The same degree bound is retained as in Delorme,
*On the spectral theorem of Langlands*, §4.1, (4.4).

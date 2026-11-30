# Cuspidal projections and their exponent decompositions

`Langlands.Global.cuspidalProjectionDecomposition` proves
`Langlands.Global.CuspidalProjectionDecompositionStatement.{u}`. For nested standard parabolics
\(Q \subseteq P\) and a compact subgroup satisfying the hypotheses of the statement,
`constantTermAutomorphy` makes the constant term \(C_Q\phi\) automorphic on
\(U_Q(\mathbb A)M_Q(F)\backslash G(\mathbb A)\). The theorem `cuspidalProjectionExistence`
then gives an automorphic function \(\psi\) cuspidal along \(Q\). For every Levi cusp form
and every adelic argument, the pairings of \(C_Q\phi\) and \(\psi\) over the norm-one
Levi quotient both converge absolutely and agree.

The theorem `cuspidalProjectionDecompositionReduction` gives uniqueness. The difference
of two projections has zero Levi pairings, zero constant terms at proper subparabolics
of \(Q\), and is fixed by the constant-term operator along \(Q\). For positive matrix
size `parabolicCuspidalVanishing` therefore forces the difference to vanish. At size
zero the adelic group is trivial, and pairing with the constant Levi cusp form detects
the difference.

The last input to the reduction is `automorphicExponentDecompositionReduction` applied to
`Langlands.Automorphic.GroupSchemeFunctions.parabolicHarishChandraFiniteness`. Finiteness
gives a finite-dimensional span of split-component translates. The exponent decomposition
on this span yields a finite sum of generalized exponent functions for ordinary left
translation. Applied to \(\psi\), it gives cuspidal automorphic summands with the required
unnormalized exponents.

The constant term and the norm-one pairing follow Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §6.2, pp. 201–202,
especially (6.8). The finite sum is the cuspidal decomposition in (6.10), §6.3, p. 203,
and the uniqueness argument uses the vanishing criterion (8.1), p. 221.
[Bernstein–Lapid](https://doi.org/10.1090/jams/1020)

Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995), I.3.2–I.3.3,
pp. 41–45, give the polynomial-exponential decomposition and its cuspidal version,
while I.3.4–I.3.5, pp. 45–48, give the cuspidal vanishing and projection results.

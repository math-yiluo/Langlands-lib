# From the pointwise shell law to the permutation recursion

`HasRootShellLaw` asks that the simple-root average at $w$ satisfy
`RootShellLaw` with dilation by $\varpi^n$, spectral value $X=z(e_i-e_j)$,
initial value at $s w$ on the maximal ideal and initial value at $w$ on the
units. This is imposed for adjacent $i,j$ and $w^{-1}i < w^{-1}j$, with
$s$ the adjacent transposition and the level normal, of finite index and
contained in the Cartan stabilizer.

`recursion_of_shell` derives `HasSphericalRecursion` from this condition and
the uniformizer order. First take the zero Cartan exponent, the entire
integral subgroup as level, and the identity permutation. Right invariance
reduces the root average to the integrand at the identity, with both initial
values equal to one. The shell formula gives eventual value
$V(1-q^{-1}X)$ for the truncated difference, with $V$ the volume of the
valuation ring. Then `eventually_ballDifference_rootAverage` and the shell
formula at general exponents compute the same integral for large truncations.
Cancelling the nonzero factor $V$ gives the recursion. All integrations use
additive Haar measure on the field, chosen internally in the final implication.

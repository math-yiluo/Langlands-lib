# Descent from a relevant Levi

`relevantDescent` proves `RelevantDescentStatement`, the relevant case of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.4(i), pp. 1193–1194, with the hypotheses stated in `RelevantDescent`.
It uses `descentFibre` from `DescentFibreProof` and the multiplicativity
`Elliptic.weight_factor` of the Levi coefficients from
`EndoscopicComparisonProof`.

For a complementary Levi $L$, the joint projection to the two translates
is surjective by `descentFibre`. Apply it to $(1,t)$ and use the last
clause of `Compatible`: every translate that occurs lies in the upper
support. This gives `RelevantCentres.exists_extension`.

In `fixed_sum` we apply the coefficient calculation of `descentFibre` with
first support $\{1\}$, first function constant $1$ and second function $a$.
The resulting sum is over the full inverse image of the two supports. Each
of its terms occurs in the upper support by compatibility, and all extra
upper terms are zero by the occurrence test. The three fixed-centre
formulas identify the coefficients relative to $R'$. The identity
$i_{R'}(G,G'(s))=i_{R'}(M,M')\,i_{M'}(G,G'(s))$ of
`Elliptic.weight_factor` splits the upper coefficient through $M'$. The
factor $i_{R'}(M,M')$ is nonzero by `Elliptic.weight_ne_zero`: since $M'$
is elliptic it is the quotient of the barred centre orders of $R'$ and
$M'$, and both are nonzero. Cancelling it yields the required equality for
arbitrary $a$.

`stable_expansion` substitutes stable descent at each upper translate and
uses equality of the restricted tests with the lower transferred tests.
Reversing the two finite sums groups the terms by $L$. For each $L$,
`integrate_inducing` establishes integrability of the weighted finite sum
and commutes it with integration over the height fibre. Applying `fixed_sum`
with $a(t)$ equal to the integrated lower character proves the result for
the given measure, including the counting measure case.

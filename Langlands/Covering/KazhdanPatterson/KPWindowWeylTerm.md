# A normalized elliptic term of the Weyl formula

Let $E$ be the cover, $Z$ its center, $W$ the determinant window of width
$rn$, and $J$ a closed subgroup containing $Z$ with $J/Z$ compact. A lifted
elliptic torus is the intended example. Write $\mu_Q$ for
`kpWindowCentralMeasure`, the image on $E/Z$ of ambient Haar measure restricted
to $W$. Assume inversion preserves $\mu_Q$.

`integral_kpWindowWeylTerm` treats a class function $\chi$, a measurable
complex function $f$, a weight $w$ on $J$, and a predicate selecting the
contributing elements. At each such $t$, suppose the measures on the
centralizer and its left quotient satisfy the compatibility and pushforward
conditions of `KPWeylIntegrationFormulaStatement`. Let $p$ be measurable on
$J/Z$, zero at the remaining elements and given at the contributing ones by
$$
p(tZ)=w(t)\chi(t)\int_{E/Z} f(xtx^{-1})\,d\mu_Q(xZ).
$$
Then the integral over $J$ of the contributing terms
$w(t)O(t,\chi\,1_W f)$ equals the integral of $p$ against any Haar measure
on $J/Z$ divided by its total mass.

The proof uses conjugacy invariance to pull $\chi$ and $1_W$ out of each
orbital integral. `kpWindowCentralMeasure_integral_conj` applies the projection
formula of `DegreeWindowOrbital`. Equality of the two measures pushed forward
to $E$ identifies the centralizer window mass there with $\mu_J(J\cap W)$.
This factor is finite and positive because the subgroup window pushes forward
to Haar measure on the compact quotient. It cancels the denominator in
`normalized_integral_subgroup_kpDeterminantWindow`. The equality concerns
total Bochner integrals. It does not imply the separate integrability assertions
of the Weyl formula or of elliptic orthogonality.

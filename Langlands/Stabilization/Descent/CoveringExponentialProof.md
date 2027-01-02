# Comparing single products on the cover

`coveringExponential` proves `CoveringExponentialStatement`, the single-product
step in the passage to exponential coordinates on the first simply connected
cover in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.9, pp. 830–832. Matching uses the supplied atlas $E$, including
its windows, the local `InRange` hypotheses on small rows and the ordinary
orbital integral formula `Atlas.rows`.
The comparison for each extension also uses compact support of the realized
group tests.

## Matching and measures

Equivariance and injectivity identify rational conjugation of the exponentials
with conjugation of the Lie representatives. This gives both separation and
equality of centralizers. Coverage follows by lifting into the stable Lie class
and using its orbit representatives.
The local regularity and image hypotheses give the remaining transversal
properties. This allows the ordinary realization law to be applied to the
actual exponentials. The Haar mass of the reference compact is finite by
compactness and positive by its nonempty interior. Positivity and constancy
of the two local half-discriminants therefore identify the unit computed at
the chosen source point with the same ratio at every representative $Y$
at place $a$. For $K_a$ the reference compact, this gives
$$
  k(i,a)=
  \frac{\operatorname{groupRoot}(\exp Y)}
       {dg_a(K_a)\,\operatorname{orbitFactor}(Y)}.
$$
The local `small` hypotheses combine into a box where all these assertions
hold, giving `Atlas.Matched`.

## Uniform pullback on the orbits

For a fixed extension let $S$ be the set of Lie tuples where the two tests
agree on every point of the exponential graph. The germ condition puts the
nilpotent tuples in the interior of $S$. At each place project the compact
support of the group test to that coordinate and bound the logarithms in the
window by a compact set. Enlarge this set by the compact support of the local
Lie test. On the exponential domains a disagreement can occur only in the
product $L$ of the enlarged sets. Indeed, either the value of the group test
is nonzero, or all factors of the Lie product are nonzero.

The joint parameter map $c(X)=(p_a(X_a))_a$ is continuous. The set
$c(L\setminus\operatorname{int} S)$ is compact and misses zero, since each
parameter vanishes exactly on the nilpotent cone. A box about zero avoids
this image. The row condition `AtValue` fixes the parameter on every rational
conjugate of every representative. Thus the same box works for all those
conjugates, though it may depend on the extension. Equivariance at the inverse
coset representatives identifies the group integrand with the product of the
Lie orbit functions.
`Quotient.out_eq` identifies the descended function at each coset with its
value at the chosen representative.

## Stable sums

Expand the group stable form by linearity on the sum of singletons in
`Indexes`, retaining each tuple even when indices coincide. For each tuple
of representatives use `integral_fintype_prod_eq_prod` with the given
σ-finite quotient measures. Multiplying `Orbit.value` by $k(i,a)$ cancels
the nonzero Lie half-discriminant, leaving the ordinary group weight times
the integral with the original quotient measure. Finally `Fintype.prod_sum`
identifies the sum over tuples with the product of the finite local sums.
Thus for the given extension $\varphi$ of $\prod_a f_a$, eventually in `boxes G`,
$$
  SO_{E.\mathrm{index}(i)}(\varphi)
    = \prod_{a\in V} \bigl(k(i,a)\,SO_{i_a}(f_a)\bigr).
$$
For a descended row `m.coordinates` uses the same `G`, index and scales by
definition, so applying this result to `m.atlas` gives `m.coordinates.Products`.

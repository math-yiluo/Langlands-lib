# Proof of the compact comparison on orbital classes

`compactComparison` proves `CompactComparisonStatement`. As in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.2, pp. 1186–1188, the key step is to exchange two finite sums. The module
imports only the statement module `CompactComparison` and the declarations it
imports.

## Recursion and expansion

For a `CompactSystem` the full sum $\sum_L \theta_L({}^c\phi_L^G(f))$ splits
into the diagonal term, which is $\theta_G([f])$ by the field `diag`, and the
proper terms $L<G$. The terms with $L\not\le G$ vanish by the field `off`.
This is the private lemma `sum_split`. Hence the recursion VIII.1.5(1),
`CompactSystem.Recursion`, is equivalent to the expansion with the diagonal
included, `CompactSystem.Expansion` (private lemma `expansion_iff`). The
equivalence uses no density or conjugation hypothesis.

## Identification with the implemented recursion

`eq_compactTheta` evaluates any solution of the quotient recursion on the
linear representatives `CompactSystem.representative`. The projection of a
representative is the original class. Well-founded induction on the finite
Levi order and one unfolding of `WellFounded.fix` therefore identify the
solution with the row `CompactSystem.compactTheta`. This holds even though
the class of a test does not determine its representative.

## Support and diagonal of the comparison maps

The same induction proves `CharacterMaps.theta_off`. If $L\not\le G$, then
$L\not\le P$ for every $P<G$. The leading term $\phi_L^G(a_G f)$ is zero by
`off`, and every proper term vanishes by induction. Every class is the class
of a test, so $\theta_L^G=0$. On the diagonal, `CharacterMaps.theta_diag`
uses the same vanishing to remove all proper terms. The remaining map is the
orbital projection after inclusion, by `diag`.

## The comparison

By `theta_off`, the restricted sum defining `CharacterMaps.comparison` equals
the sum over all Levis. For a compact test $f$, expand the ordinary
recursion applied to $a_G f$ and then each $\phi_L^G(a_G f)$ by the
comparison recursion. Linearity and exchange of finite sums give

$$
 J_G(a_G f)=\sum_L I_L\left(\sum_P\theta_L^P({}^c\phi_P^G(f))\right)
 =\sum_P\left(\sum_{L}I_L\circ\theta_L^P\right)({}^c\phi_P^G(f)).
$$

This is the compact expansion of the comparison row
(`CharacterMaps.comparison_recursion`). The equivalence of recursion and
expansion and `eq_compactTheta` then identify both $I$ with
`CharacterMaps.invariant` and the comparison row with
`CharacterMaps.compactInvariant`.

## The trace specialization

The ordinary row supported at $M$ with value $\tau$ there has expansion
$\tau\circ\phi_M^G$, since all other terms of the sum vanish. Applying
$\tau$ directly to the comparison recursion for $\theta_M$ shows that
$G\mapsto\tau\circ\theta_M^G$ solves the compact recursion with input
$\tau\circ\phi_M^G a_G$. `eq_compactTheta` identifies these two rows with
`invariant` and `compactInvariant`, which gives the five conclusions of the
last clause.

# Quotient measures for the stable orbit of an elliptic matrix

For the [geometric action](GeometricOrbit.md), `Geometric.family` constructs a
[stable orbital family](../StableOrbit/Orbital.md) with the two left quotient
measures of [Orbital](Orbital.md). This relates the matrix integrals of
Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
pp. 58–59, to the general sum over rational classes. Take an algebraically
closed Galois extension $K/F$ with $F$ of characteristic zero, and write
$G=\mathrm{SL}_2$ and $\Gamma=\operatorname{Gal}(K/F)$.

For a transporter with endpoint the scalar extension of $\delta\in G(F)$,
`quotientEquiv` identifies
$$
 G_\delta(F)\backslash G(F)\;\simeq\;
 \operatorname{Stab}_{G(K)^\Gamma}(\delta_K)\backslash G(K)^\Gamma.
$$
Indeed `fixedEquiv` intertwines $a^{-1}\delta a$ with the action of the
inverse of the corresponding fixed matrix. Membership in a stabilizer is
unchanged by inversion, so the left coset relations correspond. Pull back
the Borel structure on the first quotient by the inverse bijection to give
`quotientSpace` on the second. The bijection becomes a measurable equivalence.

Given $f:G(F)\to\mathbb C$, `test K f` extends it by zero off the fixed
points. Only values on fixed points occur in the comparison. On any coset
represented by $a$, the pullback of the general orbit function is exactly
$f(a^{-1}\delta a)$. Mapping the given measure along `quotientMeasurable`
therefore preserves the integral and gives equivalent integrability conditions
by the change of variables theorems for measurable equivalences.

For a regular norm-one element $z$ and nonnorm $u$ under `LocalClasses`,
`family` uses `twoClasses` to select the appropriate representative and its
own pushforward measure for each rational class. `family_integral` identifies
each summand with its matrix integral, `family_integrable` identifies joint
integrability with `PairIntegrable`, and `stable_sum` reindexes the stable
sum to give $O_0(f)+O_1(f)$. These results use arbitrary supplied quotient
measures. They do not establish Haar compatibility or assert convergence.

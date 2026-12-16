# Outer packet sums on the compact binary group

`CompactBinaryPacketStatement` is a binary case of the real character comparison motivated by Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`). The two sums use the extension and inverse dual character conventions of `EvenOuterPacketStatement`. The sign is motivated by Kaletha–Mezo, §4.6, p. 27 and the coset test by (6.1.1), p. 38 (`kaletha-mezo-2605-06922-v1-pdf`). The circle integral and the particular packet below are internal specializations.

## Statement

Take $d\in\mathbb R^\times$ negative and a complex square root of $d$ defining the Weil discriminant. Write $G$ for the real special orthogonal group of $2(x^2-dy^2)$ and $r=\sqrt{-d}$. There is a rotation chart $e:S^1\simeq G$ for $x+iry$ with the following properties.

* For every stable orthogonal section with this discriminant, the norm equation `Matches` for a continuous character of $G$ holds exactly for the trivial character, for every choice of dual torus coordinates. The projection from the full parameter centralizer to the full component group of the two distinct lines $1,\chi$ modulo the diagonal sign is surjective and satisfies `HasComparison`.
* `HasComparison` also holds for every surjection from a finite group to that component group.

Here `packet` has one occurrence, the trivial complex line, with trivial connected pairing. `fibre` uses the extensions of this line matched by the component character through the determinant. `HasComparison` asserts `IsCorrespondence` for that fibre. It also identifies the value of each of the two sums, `HasRefinedCosetSum` and `HasEvenExtensionSum`, uniquely with
$$
\int_{S^1} f\big(e(z)t\theta(e(z))^{-1}\big)\,d\mu(z)
$$
for every $t\in G$, continuous complex test function $f$ on $G$, circle Haar measure $\mu$ and element of the covering group mapping to the outer component. Here $\theta$ is the specified reflection action. The trace integrals use the pushforward of the same $\mu$ to the whole subgroup of $G$, with a Borel measurable structure. The displayed parametrization uses $x=e(z)^{-1}$ in $x^{-1}t\theta(x)$. No transfer factor or normalization by a stabilizer volume is included.

## Calculations proved in the module

The adjoint quotient of a torus is trivial. In the permutation model `correction_eq_one` proves the triviality of the correction directly, since a pair of different indices in dimension one is impossible. `nonsplit_sign` evaluates the discriminant at $j$ using negativity. Given the binary centralizer statement, `parameter_finite` uses the normalized section and the finite sign model. `HasComparison.evaluate` uses the determinant formula to specialize both sums to a centralizer element of determinant $-1$.

Given a rotation chart and $r^2=-d$, the reflection acts by inversion. Thus `IsRotation.orbit` computes the orbit of $e(a)$ as $e(az^2)$. Halving a complex argument gives a square root on the circle. Applying this to the ratio of any two points proves transitivity. The surjective continuous squaring homomorphism preserves Haar measure on the compact circle, as does translation by $a$. The change of variables for their composite gives `IsRotation.orbital_integral`, with value $\int f(e(z))\,d\mu(z)$. Finally `IsRotation.trace_integral` proves integrability using continuity on the compact circle and changes variables along `liftChart` to obtain the subgroup integral in the trace convention.

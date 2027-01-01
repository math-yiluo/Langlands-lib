# Proof of compatibility of the character heights

`Langlands.Stabilization.Descent.heightTransfer` proves
`HeightTransferStatement`, the character comparison for the endoscopic
step in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.5.3 (1), p. 695, under the stated diagram hypotheses.
It compares one pair of invariant rational characters $\chi,\psi$.
The matching charts and the common rational shift $c$ are hypotheses.

In the affine normalization of VI.1.1, pp. 592–593, the height is zero
at a rational origin. Outside $V$ the local hyperspecial coset has
height zero in the local normalization. Thus the coordinate of a coset
representative relative to the rational origin contributes the negative
of the local height of that origin. Accordingly `SupportHeight.completed`
uses $x_v,y_v$ on $V$ and $\xi_v,\zeta_v$ off $V$.

First `project_map` computes the projection of an $E$-point of the base
change after a group morphism. The pullback projection commutes with the
morphism. Consequently invariance of the global character under the twist
still holds on these points. In `evaluate_conj` the two factors from
the conjugator cancel.

For each pair in `Matches`, use the common torus parameter in the
geometric norm relation. Removing both conjugators leaves the product
of the torus value and the value at the pinned origin on either side.
The first factors agree and the second differ by the image of $c$.
By `evaluate_lift`, character evaluation commutes with extension of
coefficients. In `matches_units`, injectivity of the embedding of the
completion then gives
$\chi(x_v)=\psi(y_v)c_v$ in the local unit group, with the same argument
for the exterior representatives.

`log_difference` turns the unit equality into an equality of adelic
$\mathbb G_m$-points after insertion at $v$. This uses the comparison
with units at $v$ and the value $1$ at every other place. Taking the
tautological character logarithm and using its functoriality (`eval_map`)
gives, for the two completed local logarithms $f_G,f_H$,
$$
f_G(v)-f_H(v)=\log |c_v|_v.
$$
Here $\log |c_v|_v$ denotes `localLog` for the identity character of
$\mathbb G_m$, with the normalized absolute value at $v$.

Since the exterior representatives lie in the respective compact subgroups
at almost every place, `completed_finite` gives finite support for both
functions. Hence the difference of the heights is the sum of $f_G-f_H$.
Applied to this difference and the diagonal adele of $c$, `eval_completed`
identifies the sum with the adelic logarithm of $c$. This vanishes by
the product formula (`rationalNormOne` and `characterLog_eq_zero_iff`).

# Restriction of regular weighted orbital integrals

`ordinaryRestriction` proves [OrdinaryRestrictionStatement](OrdinaryRestriction.md).
It implements the argument of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, III.2.7, printed pp. 338–339, in
fixed measure coordinates. The quotient equivalence, compatibility of
weights and discriminants, and induction data are hypotheses.

## Change of variables

In the normalization of II.1.2, pp. 185–186, the regular integral for
a Levi point $\gamma$ strongly regular in the ambient space is

$$
J_{\widetilde M}^{\widetilde G}(\gamma,\omega,f)
= D^{\widetilde G}(\gamma)^{1/2}
  \int_{M_\gamma(F)\backslash G(F)}
    \omega(x) f(x^{-1}\gamma x) v_{\widetilde M}^{\widetilde G}(x)\,d\dot x
$$

when $\omega$ is trivial on $M_\gamma(F)$, and zero otherwise.
The quotient uses the neutral centralizer, which at these points agrees
with the ambient neutral centralizer. `regularJ` uses the corresponding
ambient quotient and a single square root of the absolute moving
discriminant. The weight includes the measure on the relative real
space. III.2.7 takes trivial characters.

For a `RegularOrbitMap` with quotient equivalence $e$, `integrand` shows
that the integrand for the restricted test equals the model integrand
composed with $e$. The weights agree by hypothesis. The kernel condition
makes the character test agree on the two sides. If it fails, both
`weightedOrbit` functions vanish. If it holds, choose a representative
$x$ of the source coset. Its image represents the model coset, the
characters agree there, and restriction evaluates the test at the image
of the twisted conjugate, which is the corresponding model conjugate.

The measure-preserving equivalence gives both directions of integrability
by `integrable_comp_emb` and equality of the integrals by `integral_comp'`.
The matching discriminants then give equality of the two `regularJ` values.
This argument transfers convergence whenever it holds on either side.

## Invariant recursion and regular support

For a geometric distribution $v$, the extension `InvariantInputs.integral`
agrees with `InvariantInputs.row`. On the class $[g]$ of a compact test,
`eval_invariant` unfolds the descended difference of II.1.6, pp. 197–198,
to give

$$
I(v)([g]) = J(v)(g) - \sum_l I_l(v)(\phi_l(g)).
$$

At a Levi point strongly regular in the ambient space, `sourceStabilityLaws`
puts both corresponding orbital evaluations in their respective geometric
subspaces. Lift the model test class to a compact representative. Restriction
of its class is the class of its restriction, and the transpose of Levi
restriction carries the source evaluation to the model evaluation. The
hypotheses `source` and `model` identify the two compact terms with the
integrals compared above. Reindex the sum by the bijection of proper Levi
indices. Each summand agrees by compatibility of restriction with $\phi$
(III.2.6, p. 338) and the induction hypothesis on almost compact classes.

Finally, write $r$ for the transpose of Levi restriction and $s$ for
restriction of ambient test classes. Consider the subspace

$$
r^{-1}(\operatorname{regularGeom}(K)) \cap
\ker\bigl(s^*\circ A.\mathrm{integral} - B.\mathrm{integral}\circ r\bigr).
$$

The evaluation correspondence and `sourceStabilityLaws` put each source
orbital generator in the inverse image. The calculation on test classes
puts it in the kernel. The spanning hypothesis therefore gives both
preservation of regular support and the invariant integral identity for
every distribution in `regularGeom L`.

# Rational semisimple parts and geometric support

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.1–2, the support condition for a finite union \(O\) of
semisimple conjugacy classes uses the set of \(\gamma\) with
\(\gamma_{\mathrm{ss}}\in O\). The set identity below works for every
subset \(O\), independently of the finite orbit condition on distributions.

Let \(G\) be connected reductive over a field of characteristic zero and
\(\alpha\) an automorphism. In left coordinates `jordanBase hG α x` is
the unique twisted semisimple \(s\) with
\[
 x=u s=s\alpha(u)
\]
for a rational unipotent \(u\). Existence and uniqueness come from
`Langlands.TraceFormula.GeometricKernel.existsUnique_semisimplePart`.
The two definitions of unipotence test the same nilpotence conditions
in all finite dimensional matrix representations. The equality of the
two products is precisely membership in the twisted centralizer, by
multiplication on the left by \(u^{-1}\). Thus `isSemisimplePart_iff`
identifies the decompositions, and uniqueness gives
\[
 \operatorname{overSemisimple}(\alpha,O)
 = \operatorname{jordanBase}(h_G,\alpha)^{-1}(O).
\]
In particular disjoint sets give disjoint supports. The map commutes
with twisted conjugation by equivariance of the decomposition and fixes
exactly the semisimple points, hence is idempotent.

`jordanParameter_iff` reduces the parameter condition to
\(p(x)=p(x_{\mathrm{ss}})\) at each point. One direction uses the
decomposition of \(x\), and the converse uses uniqueness to identify the
semisimple part of any commuting product. Precomposition with `jordanBase`
therefore gives a Jordan parameter for any set map.

For an auxiliary extension `E`, the projected semisimple part is
semisimple by `twistedSemisimple_project`. Projection preserves the
centralizer condition by `E.project_conj` and unipotence by restriction
of representations. Uniqueness downstairs proves `jordanBase_project`.
Taking inverse images now commutes with `overSemisimple` under this
projection, and pullback preserves Jordan parameters.

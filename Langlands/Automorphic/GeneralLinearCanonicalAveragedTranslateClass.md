# Compact averages of translates of continuous classes in canonical L²([GL_n])

Let \(F\) be a number field, \(G = \mathrm{GL}_{r+1}\), and let
\(\mathrm{act}\) be the right regular representation of \(G(\mathbb A)\) on the
canonical space \(L^2\) of the quotient of \(G(\mathbb A)\) by the rational
points and the split centre (`canonicalL2RightAction`). Let \(K_\infty\) be the
archimedean standard compact subgroup with normalized Haar measure, and
`compactParameter F r` its inclusion into the adelic points.

`CanonicalAveragedTranslateClassStatement F r` makes the following
assumptions:

- \(v\) is the canonical class of a continuous rational-invariant function
  \(f\) (`IsCanonicalGeneralLinearFormClass F r v f`);
- \(w\) is a continuous weight on \(K_\infty\);
- \(a\) is an adelic point.

Under these assumptions there is a continuous rational-invariant function
\(f'\) such that the Bochner integral
\[
  \int_{K_\infty} w(\kappa)\, \mathrm{act}(\kappa)\,\mathrm{act}(a)\, v \, d\kappa
\]
in canonical \(L^2\) is the class of \(f'\), and
\[
  f'(g) = \int_{K_\infty} w(\kappa)\, f(g\,\kappa\, a)\, d\kappa
  \qquad (g \in \mathrm{GL}_{r+1}(\mathbb A)).
\]
`canonicalAveragedTranslateClass` proves it.

## Proof

The class \(v\) corresponds, under the identification `canonicalL2Equiv` with
the \(L^2\) space of the positive-torus quotient, to a class with a continuous
representative \(h\) whose pullback is \(f\). The identification commutes with
Bochner integrals, since it is a linear isometry, and intertwines the right
regular representations (`canonicalL2Equiv_rightAction`). Moreover
\(\mathrm{act}(\kappa)\,\mathrm{act}(a) = \mathrm{act}(\kappa a)\). So the
average corresponds to
\(\int w(\kappa)\, \rho(\kappa a)\, v' \, d\kappa\) on the positive-torus
quotient, with \(v'\) the class of \(h\).

`groupSchemeQuotientL2IntegratedRepresentative`, applied to the continuous map
\(\kappa \mapsto \kappa a\), shows that this integral is almost everywhere
equal to the continuous function
\(q \mapsto \int w(\kappa)\, h(q\,\kappa a)\, d\kappa\)
(`weightedQuotientOrbitIntegral`). The function \(f'\) is its pullback, and
its values are computed from the description of right translation on the
quotient (`LeftCosetSpace.rightTranslate_mk`).

This identifies the compact averages of translated pseudo-Eisenstein packets
with explicit continuous functions, as needed to compare them with finite
combinations of packets.

# Weighted Lie algebra integrals on equisingular orbits

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), I.5–6, p. 45, III.1 and its remark, pp. 48–49, defines
the integral when \(G_X=M_X\) and deduces convergence from a group integral
after dilation. III.3(a), p. 49, gives its support property.

Let \(F\) be a characteristic-zero nonarchimedean local field. Use untwisted
Arthur heights `A` and an ambient Lie algebra point \(X\) whose full rational
stabilizer \(Z\) lies in the Levi. For the application \(X\) is the image of a
Levi element. `torus G X` denotes \(Z\) in the formulas even for a non-toral
stabilizer. Give \(Z\) a Haar measure and \(Z\backslash G(F)\) the corresponding
quotient measure with respect to the ambient Haar measure, as in `OrbitMeasure`.
Write \(d_X=|D^{\mathfrak g}(X)|_F^{1/2}\), using `orbitalDiscriminant` and the
residue-normalized absolute value. `equisingularDensity` is the integrand in
`equisingularLieJ`,
\[
 J(X,f)=d_X\int_{Z\backslash G(F)}
 f(\operatorname{Ad}(g^{-1})X)\,v_M(g)\,d\dot g .
\]
The weight `quotientOne` uses an arbitrary representative and is independent
of it by the Levi invariance of `arthurOne`.

For a nonzero scale \(s\), `ScaledOrbit` gives a Levi group point \(p\)
with ambient image \(y=e(sX)\) in a chart `e`, group Jordan data and an
equisingular centralizer model `C`. Write \(H\) for the image of the rational
points of its identity component. The data include \(H\le Z\), a measure on
the orbit by \(H\), and `Components`, which normalizes the intermediate
finite quotient \(H\backslash Z\) by counting measure. The ambient Haar
measure for the two orbits is the same. The kernel associated with the
exponential chart is used to obtain extensions of tests and need not supply
this orbit measure.

`EquisingularOrbitalStatement` assumes `EquisingularJLawsStatement`,
`GroupKernelStatement` and `OrbitalDiscriminantStatement`. It asserts the
following conclusions for a chart satisfying `IsTraceChart`.

* At each supplied scale the full rational centralizer of \(y\) is \(Z\).
  For any `ChartExtension` \(\varphi\) of \(f\) at this scale, the Lie
  integrand is absolutely integrable, and
  \[
  d_X J_{\rm group}(p,\varphi)
    = d_{y_s}\,[Z:H]\,J(X,f).
  \]
  Here the group integral is `ParabolicHeights.equisingularJ` for the
  trivial character and Lebesgue volume of the relative height space.
  The factor \(d_{y_s}\) is `sqrtDiscriminant` at the ambient image of
  the semisimple part from the group Jordan data. The component count
  occurs because this group integral uses the quotient by \(H\).
* At a regular point the Lie integral agrees with `weightedJ` for the same
  orbit measure.
* Given `ScaledOrbit` at arbitrarily small nonzero scales, the integral
  converges absolutely for every Schwartz–Bruhat test, is complex linear,
  and vanishes on tests vanishing along the entire orbit.

The comparison uses conjugacy reflection for pairs of points inside the
chart, so it does not require a conjugation-invariant chart domain. The
existence of the chart, of the group Jordan and measure data, and the
group convergence theorem are separate inputs. There is no assertion here
of a limiting formula outside the equisingular case.

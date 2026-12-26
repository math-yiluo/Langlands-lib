# Extension of compact weighted rows to geometric distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–186, and II.1.5, pp. 194–196, fix the point
normalization and extend the modified integral by linearity. Vol. 2,
VIII.1.9(1)–(2), pp. 954–955, gives the compact recursion and support
assertion. `TwistedGeometricStatement` implements this passage from
[point rows](TwistedRecursion.md) to `sourceGeom M` under explicit
generation, relation and descent hypotheses.

## Measures and generators

Fix a bottom twisted Levi \(M\). For a rational point \(p=u s\) with
semisimple part \(s\), the generator acts on a compact test by
\[
 \gamma_p([f])=D^{\widetilde M}(s)^{1/2}
   \int_{M_p(F)\backslash M(F)}
          \omega(x) f(x^{-1}p x)\,d\dot x .
\]
Here \(M_p\) denotes the neutral centralizer. `weightedOrbit` gives zero
when the character is nontrivial on its rational points. `OrbitMeasure`
uses the fixed Haar measure of the source space and the chosen Haar
measure on this subgroup. `PointMeasures.transport` requires the Levi
embedding to carry the latter to the subgroup measure in the ambient
point formula. This trivializes the measure lines in II.1.5.

The hypotheses on the ordinary point integral are integrability on every
test, vanishing on the orbital kernel, and agreement at every level with
a fixed reference level. These are inputs from the local orbital integral
and geometric distribution theory used in II.1.5, with the quotient
and measure conventions of `Endoscopy.SimultaneousTransfer` and
`Endoscopy.GeometricTransfer`. The definition chooses a geometric class
realizing the reference formula, with zero as a fallback. The first
assertion gives the formula at every level and proves that the rational
twisted orbit of \(p\) carries this class.

## Extension and support

Write \(B(u)=\sum_p u_p\gamma_p\) for finitely supported coefficients.
`Presentation` specifies the two inputs from the linear extension of
II.1.5, p. 196, used here.

* If a finite union of rational orbits \(O\) carries \(d\), then \(d\)
  belongs to the span of the generators for \(p\in\overline O\).
* Every relation \(B(u)=0\) implies
  \(\sum_p u_p J_M^g(p,\cdot)=0\) at each level \(g\). The forms here
  are the [modified limits](TwistedSingular.md) of the local trace
  formula with the stated convergence assumptions.

The first input uses the carrying sets of `GeometricTransfer.onSet`.
Both inputs are hypotheses about the measured generators. The extension
uses a linear right inverse of \(B\) when surjective, with default zero.
`weighted` takes the finite combination of the point forms for those
coefficients. The assertion gives its evaluation on **every** presentation.

With the density, conjugation and height hypotheses `PointLaws`, apply
`compactTheta` with values in the dual of the geometric space and
transpose back. The resulting linear maps uniquely extend the compact
point rows and satisfy
\[
 {}^c I_M^g(d,[f])=J_M^g(d,f)-
    \sum_{l<g}{}^c I_M^l(d,{}^c\phi_l^g(f)).
\]
For each compact class in level \(g\), one compact set in the bottom
space suffices for all \(d,O\). The value vanishes if \(O\) misses the
twisted conjugates of that set. Finally the height law of II.1.6–7
extends to any multiplier \(b\) constant with value \(c\) on the
ambient heights of the points of \(\overline O\). Cutting the test by
\(b\) then multiplies the compact value by \(c\).

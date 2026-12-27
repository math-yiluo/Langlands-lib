# Logarithmic coordinates on the real Jordan quotient

Let \(x^2=\varepsilon^2=1\), \(J=\operatorname{jordan}(x,\varepsilon)\),
\(G=\mathrm{SL}_2(\mathbb R)\), and \(C=Z_G(J)\). The continuous
injection `orb` sends \(Cg\) to \(g^{-1}Jg\). Equality of two such
conjugates says that the representatives differ by left multiplication
by an element of \(C\).

Write \((a,b)\) for the top row of `orb`. On \(b\ne0\) the formula
`Cone.conjugate` for a Jordan conjugate gives \(\varepsilon b>0\).
Here `chart` takes the values
\[
  r=a-x,\qquad t=\log(\varepsilon b).
\]
Lean uses a total measurable function. The inverse formula on the
quotient requires \(b\ne0\). Define
\(D(t)=\operatorname{diag}(e^{-t/2},e^{t/2})\) as in `RealPlane.shift`,
and let \(n(u)\) denote the lower unipotent with lower entry \(u\).
Direct computation gives `chart_shift` and `chart_shear`. Right translation
by \(D(v)\) takes \((r,t)\) to \((r,t+v)\), while right translation by
\(n(\varepsilon s)\) takes it to \((r+s e^t,t)\).

The map `chartLift` takes \((r,t)\) to the class of
\(D(t)n(r/(e^t\varepsilon))\). It is continuous and gives a conjugate
with top row \((x+r,\varepsilon e^t)\), yielding `chart_chartLift` on
the entire plane. For `chartLift_chart`, the trace determines the lower
right entry and the determinant then determines the lower left entry
because \(b\ne0\). Apply injectivity of `orb`. These chart identities
are direct matrix consequences of the orbit parametrization in
`RealConeOrbit`.

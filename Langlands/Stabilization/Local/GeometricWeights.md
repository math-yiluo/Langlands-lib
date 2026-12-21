# Rational weights in a matching row

`Langlands.Stabilization.Local.GeometricWeightsStatement` isolates the
passage from stable classes to ordinary conjugacy classes in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.2, printed pp. 1152–1153. It concerns one row on the strongly
regular locus. Its two conclusions are useful before summing over
endoscopic data or integrating over the elliptic set.

## Classes

Work in the rational charts of `Endoscopy.SimultaneousTransfer`. Let
\(M\) be connected reductive over a field of characteristic zero, with
twist \(\theta\). Use norm data `N` to a second chart and an auxiliary
projection `E` to that chart. Fix a strongly regular auxiliary point
\(\delta\) and suppose the row `N.locus E δ` contains the point represented
by `g : Regular θ`. Then `MatchingClasses` says that a rational point of
\(M\) belongs to the row exactly when it is geometrically twisted conjugate
to \(g\). On this locus this is the stable class (vol. 1, I.4.4, p. 81).
Each finite set of representatives `R` of the row gives a stable transversal
with the very same representatives. Thus \(X(g)\) is finite and
\(k(g)=|R|\). The assertion assumes a transversal for the counting step.
It does not require connectedness of the full centralizer.

## Weights

`RationalWeights` uses the same charts, now with a locally compact ring
topology on the field and an affine, locally finite type source. Start with
a nonempty transversal `R`. The conclusion first supplies finiteness of
\(X(y)\) for each \(y\in R\). Choose a twisted split component, regular
models of the centralizers and `EllipticMeasure` data at all representatives.
Write \(C_y\) for the full twisted centralizer, \(c_y\) for the index of
\(C_y^\circ(F)\) in \(C_y(F)\), and \(q_y\) for the mass of the given
quotient measure on \(A_{\tilde M}(F)\backslash C_y^\circ(F)\).
`GeometricIndices.fullVolume` uses counting measure on the rational
component quotient. It sums \(q_y\) once for each member of
\(C_y(F)/C_y^\circ(F)\), so the mass in this normalization is \(c_y q_y\).
No comparison with an independently chosen Haar measure is asserted.

Take the split-centre action `S` and an elliptic endoscopic datum `D`
with finite outer automorphism group of order \(o\). Write
\(i=\texttt{endoscopicCoefficient}\ S\ D\) and
\(d=\texttt{dTheta}\ N\). The external input from the endoscopy of
vol. 1, I.4.17 (5), p. 112, as used on p. 1153 of vol. 2, is the equality
at every \(y\in R\)
\[
 i=o^{-1}r v^{-1}d^{-1}k(y)^{-1}\operatorname{fullVolume}(y).
\]
In the application \(r=k(\delta)\) counts the rational classes in the
endoscopic stable class (using the K-group in the archimedean case) and
\(v\) is the mass of the endoscopic centralizer modulo the split component.
The implication works for any positive integer \(r\) and positive real
\(v\). The compatibility of the datum, norm chart, and measures needed to
apply I.4.17 (5) is external to this implication.

For the coefficient \(B=i o r^{-1}v\) in X.3.2 (1), the conclusions are
\[
 \frac{B}{k(y)} = d^{-1}x(y)^2 i'(y)\quad(y\in R),\qquad
 B=\sum_{y\in R}d^{-1}x(y)^2 i'(y).
\]
The intermediate display after (1) on p. 1153 has \(x(\gamma)^{-1}\).
Using I.4.17 (5) directly gives \(B/k(y)=d^{-1}c_y q_y/k(y)^2\), hence
the square in the lemma on p. 1152 by \(x(y)=c_y/k(y)\) and
\(i'(y)=q_y/c_y\). This coefficient identity leaves the disintegration of
the elliptic measure and the identification of endoscopic orbits separate.

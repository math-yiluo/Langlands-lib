# Full-Levi convergence at strongly regular real elements

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.1.3, p. 474, uses the modified limit of II.1.5(1), p. 194.
The original limit is II.1.2(2), p. 186, with the equisingular integral
of II.1.2, pp. 185–186. `RealFullRegularStatement` specializes both to
\(\tilde M=\tilde G\) and a strongly regular real point \(p\).

Use the identity chart `fullLeviChart D`, the central height space
`centralSpace R` and Euclidean volume on the relative space. Write
\(H_p\) for the real points of the neutral twisted centralizer in
`ArchIntegrals.Neutral`. The statement identifies the image of the
neutral centralizer in the perturbation data `X` with \(H_p\). It supplies
a Haar measure \(dh\) on `X.neutral p.val` whose pushforward under
the specified identification `e` is the measure of `N.measure p`.
This choice is independent of the test function.

With \(dg\) from `D`, let \(d\nu_p\) be the corresponding quotient
measure. The common limit is
\[
 I(p,f)=D^{\tilde G}(p)^{1/2}
   \int_{H_p\backslash G(\mathbb R)}
     \omega(x) f(x^{-1}p\theta(x))\,d\nu_p(H_px),
\]
with the convention of zero for a character nontrivial on \(H_p\).
Here the discriminant is the absolute moving determinant. The same
`ArchIntegrals.source` is expressed using the full stabilizer and its
rational component index in `ArchIntegrals.source_apply`. The hypothesis
`ArchIntegrals.SourceConverges` is absolute integrability of those full
stabilizer integrands for compact smooth tests. The Endoscopy result
`ArchIntegrals.source_converges` obtains it from
`Transfer.Archimedean.OrbitalStatement` for finite-dimensional Lie charts.

For every such test \(f\), the assertion is
\[
 \lim_{H\to 0}\mathrm{mwSum}(H)=
 \lim_{H\to 0}\mathrm{arthurSum}(H)=I(p,f),\qquad
 \mathrm{weightedJ}=\mathrm{arthurJ}=I(p,f).
\]
Both limits use `regularApproach`, which here allows every central
height. The sole Levi term has correction one, and the relative space
is zero dimensional with Euclidean mass one. This is the elementwise
normalization underlying the full-Levi case of V.1.3.

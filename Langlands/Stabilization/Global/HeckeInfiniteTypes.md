# The joint infinite Hecke space and compact types

Arthur, *The Endoscopic Classification of Representations*, §3.1,
pp. 125–126 and 129, uses the Hecke space on the component of (3.1.3).
For compact type control in transfer see Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, IV.3.3–5,
pp. 460–464. `HeckeInfiniteTypesStatement` compares the two notions
of finiteness in the joint archimedean block used in `SimpleTrace`.

Let \(D\) have trivial central subgroup, a maximal compact subgroup
\(K\) at infinity and a twist separating the infinite and finite
factors. The twist induces a continuous automorphism \(\theta_\infty\)
on the infinite group. The component is written in its left chart,
with the two actions on functions given by
\[
 f(x)\longmapsto f(k^{-1}x),\qquad
 f(x)\longmapsto f(x\theta_\infty(k)).
\]
The underlying tests are continuous compactly supported plot-smooth
functions on the whole infinite group.

For any specified local symmetries the span of the infinite slices of
global symmetric Hecke tests embeds by the identity on functions into
these tests. Each image lies in a sum of finitely many isotypic parts
for both actions, with one finite type set for the two sides.
For identity local symmetries this condition characterizes the image.
The extension uses an unscaled finite characteristic function. Its
slice at the finite identity is the prescribed infinite function.
These two assertions supply the compact type conditions on the target
and source maps in `SimpleSpectrum.TraceComparison` when the tests are
identified in these charts.

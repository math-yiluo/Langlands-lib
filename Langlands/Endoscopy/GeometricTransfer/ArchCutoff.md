# Smooth cutoffs from invariant parameters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.2 (2), p. 122, use an invariant smooth function equal to one near the
prescribed semisimple fibers. This module derives that step when a smooth
parameter separates the desired fibers, including the support modulo a
central torus in I.2.4, pp. 34–35, and I.5.6, pp. 131–133.

## The parameter and regular evaluations

For `V : ArchTest.Space I G p`, `Space.orbital` equips an orbital family
$D_j$ on these tests with the smooth inductive limit topology and the
underlying realization as functions on $G$. Write $p:G\to B$ for the
projection, the identity for ordinary tests. Suppose $\tau:B\to P$ is
continuous, $P$ is a finite-dimensional real normed vector space, and
$\tau\circ p$ is smooth. Assign parameters $r_j\in P$ to regular indices.
`OnFibers` requires $D_j(f)=0$ whenever $f$ vanishes on the fiber of
$\tau\circ p$ over $r_j$. The choice of parameter and this dependence on
fibers are inputs.

Given any closed $s\subseteq P$, `Space.cutoffs` proves `ArchOrbital.Cutoffs`
for $(\tau\circ p)^{-1}(s)$ and the pullback by $r$ of the neighborhood
filter of $s$. In particular $s$ may be finite or empty. Two properties of
the tests enter the proof.

* `CompactImage` makes the parameter image of the closed support compact.
  For a test supported off the prescribed fibers, the complement of this image
  is a neighborhood of $s$. All evaluations over that neighborhood vanish.
* `Multipliers` allows multiplication by smooth pullbacks from downstairs.
  A neighborhood in the regular filter contains the inverse image of a
  neighborhood of $s$. Mathlib's smooth partition of unity theorem gives
  a smooth scalar function equal to one near $s$ and zero outside this last
  neighborhood. Pull it back to multiply tests. Subtracting the value at
  $r_j$ times the original test gives zero on the fiber, so the orbital
  evaluation scales by precisely this value.

## Verification on the two test spaces

For ordinary tests, compactness follows from compact support and
multiplication preserves it. For auxiliary tests, a multiplier constant on
central translates preserves the inverse-character law and does not enlarge
the closed support. Assume $p$ is continuous, open and surjective onto a
Hausdorff space and that points of each fiber differ by a central translate.
Since the character never vanishes, the nonzero locus is saturated. Openness
and continuity commute inverse image with closure, so the closed support is
the inverse image of the closure of the projected nonzero locus. Surjectivity
then identifies the image of the closed support with this closed set. It is
compact by the defining bound on support downstairs.

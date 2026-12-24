# Simultaneous cutoff on regular chart regions

This module applies uniform derivative estimates to the orbital topology
and Taylor expansions of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.5.2, pp. 121–124.

`ArchOrbital.Chamber.Patches` describes open regular regions in the
parameter spaces of the charts, with maps to regular orbital indices.
On each region the orbital function agrees near zero with the corresponding
smooth extension. Agreement near zero on all these regions detects
agreement along the specified orbital filter `L`.

Fix a continuous linear map $P:E\to A.Q$ from a space of representatives.
The other hypotheses concern multiplication and the topology on $E$.

* Each chart has a family of shrinking multipliers with bounds on the
  growth of derivatives. For each orbital test and all sufficiently small
  positive radii the products on all regular regions together are realized
  by a single representative under $P$.
* For each zero neighborhood of $E$, sufficiently small derivatives on all
  regions through some finite order imply membership in that neighborhood.

For finitely many charts, `Patches.representatives` obtains representatives
having the original germ since each multiplier is one near zero.
On the entire region the resulting values equal the product with the
smooth extension. Indeed, on the shrinking ball agreement with the
extension holds for sufficiently small radii, and off the ball the
multiplier vanishes.

`Patches.order` takes the maximum of `cutoffOrder` over the charts and
derivative orders under consideration. Vanishing through this order gives
uniformly small derivatives of all the products by `Shrinking.small`.
Openness of the regions transfers these bounds to the derivatives of the
orbital functions. This proves `Patches.stage`, including the shrinking
property of `Chamber.Stage`.

With a complete first countable space of representatives, finite-dimensional
charts, cutoffs for `S` and `L`, and rays over `S`, `Patches.injective`
deduces separation on the local quotient by regular directions. The chart
and simultaneous multiplication hypotheses still require geometric
verification in applications.

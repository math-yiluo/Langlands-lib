# Compatible measures in the regular stable sums

Arthur, *A stable trace formula I. General expansions*, §1, pp. 18–19
and 21, relates the orbital integral of an ordinary lift to the chosen
basis vector in (1.4) and sums over ordinary classes for (1.6). These
conventions matter for central translation in *A stable trace formula III*,
§2, p. 16. A change of scalar common to the whole stable sum preserves its
kernel. Independent changes on the ordinary terms need not do so.

## Lifts and measures

For a regular stable class $\delta$, `DistributionBasis.RegularLifts`
chooses a component and a point $x_c$ in its height domain for each
ordinary orbital index $c$ of $\delta$. The orbit modulo the central torus
is exactly $c$. The points are pairwise geometrically conjugate at each
place through the frame **before** dividing by the torus. Each point has
a `QuotientMeasure` from `OrbitalLift` on the left quotient of the domain
by the centralizer of the point. Write $I_c(f)$ for its orbital integral.

`CommonRatio` specifies the normalization. Take central multipliers $k_c$
in the corresponding domains, pairwise geometrically conjugate at every
place. Suppose the products $k_c x_c$ are also pairwise geometrically
conjugate and represent, via a bijection $e$, the ordinary indices of
another regular stable class. The quotient measures stay fixed since
multiplication by a central element leaves the centralizer unchanged.
For this family of products the integral at $k_c x_c$ must be
$b\,D_{e(c)}(f)$ for a single $b\in\mathbb C^\times$, where $D_{e(c)}$
is the orbital basis distribution. The scalar can include a common
discriminant factor. This is an explicit measure compatibility assumption.

`RegularNormalization` requires lifts and this convention on every regular
stable class, integrability on the chosen lifts for all tests, and the
formula
$$
 f\in D.\mathrm{stablyNull}\quad\Longleftrightarrow\quad
 \sum_{c\in\delta} I_c(f)=0\quad\text{for every }\delta.
$$
No construction of the measures or existence of compatible bases is asserted.

## Consequences

* `CommonRatio.value` takes $k_c=1$ and $e$ the identity to get
  $I_c(f)=aD_c(f)$. Together with integrability this proves the individual
  measure ratios in `RegularNormalization.orbitalRatio`. Factoring $a$ out
  of each finite sum and cancelling it proves `RegularNormalization.kernel`,
  the equality with `regularStableKernel` computed from basis vectors.
* `RegularNormalization.compatible` uses `RegularOrbitTranslationStatement`
  for the bijection $e$ induced by a bounded-outside rational central
  element $z$. The local images of $z$ are compatible through the frame,
  and the products represent the translated orbits. By
  `OrbitalLift.integral_eq` the value at $x_c$ on $f(z\,\cdot)$ equals
  the value at $z x_c$ on $f$. Applying the two measure ratios yields
  $D_c(f(z\,\cdot))=a^{-1}bD_{e(c)}(f)$, uniformly in $c$.
* `regularStableDual` is the subspace of distributions in each part
  annihilating `regularStableKernel`. As in STF I §5, p. 75 before (5.3),
  `RegularStableBasis` specifies a basis of this subspace included in the
  extended basis. `RegularNormalization.stableSpan` maps the span of this
  basis into the ambient part. By the kernel equality each image is stable,
  and conversely every stable extended basis vector lies in the subspace.
  Hence precisely the span required by `StableSpan` is obtained.

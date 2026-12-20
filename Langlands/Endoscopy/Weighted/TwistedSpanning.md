# Character-equivariant spanning on a class fiber

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.1, pp. 119–120 and II.2.1, pp. 259–260, consider orbital integrals with
character and distributions carried by finitely many conjugacy classes. The
restriction on the character at a stabilizer matters when passing from
geometric support to generators. `TwistedSpanningStatement` formulates a
sufficient criterion for this passage in the setting of `OrbitalSpace`.

For a locally compact, σ-compact nonarchimedean group acting continuously
on a locally compact, totally disconnected Hausdorff space, take a locally
constant character $\omega$ valued in $\mathbb C^\times$. Equivariance means
that pushforward by $g$ multiplies the distribution by $\omega(g)$.

* `StabilizerPositivityStatement` concerns a transitive action. A nonzero
  equivariant distribution forces each stabilizer value to be a positive
  rational number in $\mathbb C$. This condition, `PositiveStabilizer`,
  amounts to triviality on the stabilizer if the character is unitary.
  The rational condition comes from comparing compact open indicators on
  the open orbits of the kernel of the character.
* `CharacterSpanningStatement` concerns a closed invariant subset $Z$
  consisting of finitely many orbits. Suppose a subspace contains, for each
  $x\in Z$ passing this test, an equivariant distribution supported on
  $\overline{Gx}$ whose support contains $x$. Then every equivariant
  distribution supported on $Z$ belongs to the subspace. The criterion
  allows removal of a relatively open orbit by subtracting a multiple of
  the supplied distribution, or by vanishing when positivity fails.
* `OrbitalSpanningStatement` applies the criterion to a surjective test
  quotient with invariant class map $\pi$ as in `OrbitalSpace`. The class
  space is locally compact, totally disconnected and Hausdorff.
  `CoversFiber` requires a generator in $U$ at each point of the fiber
  passing the test, with the two support properties after precomposition
  by the test quotient. Coverage over $c$ places the local dual
  `geometricAt A (classFilter p c)` in the span of $U$. Coverage over
  every class puts each functional satisfying `OnFiniteOrbits` in that
  span. The latter reduction uses the finite union of whole fibers
  containing the given orbits. Precomposition is injective by surjectivity
  of the test quotient.

This is a derived statement. It assumes the generators and their support
properties. In particular, positivity alone does not assert existence of
an orbital integral.

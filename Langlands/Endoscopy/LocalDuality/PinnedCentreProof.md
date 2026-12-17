# The fixed dual centre in pinned coordinates

`Langlands.Endoscopy.LocalDuality.pinnedCentre` proves
[`PinnedCentreStatement`](PinnedCentre.md). Given `TorusFundamentalStatement`
and `MaximalTorusQuotientStatement`, the comparison sends a fixed character
of the algebraic fundamental group to its restriction along the specified
maximal torus. In the evaluation topologies this is an isomorphism of
topological groups onto the pinned fixed centre.

## Two tests for invariance

Let $D$ be the based datum, $Y$ its cocharacter lattice and $s$ the based
action. For a character $\kappa$ trivial on the coroots,
`Ngo.dualCentreSections_val` identifies the corresponding central section
with `dualSection D κ`. By `Ngo.dualPointAction_section`, applying the
pinned automorphism to that section gives the section of the transformed
character. Injectivity of `dualSection D` now gives `pinnedSectionCriterion`.

Suppose the ordinary action $a$ on the root datum and the action $\rho$ on
$Y$ satisfy $a(\sigma)^\vee=\rho(\sigma^{-1})$, where the left side denotes
the contravariant coweight map. Suppose also that
$s(\sigma)=w_\sigma a(\sigma)$ as datum automorphisms, with $w_\sigma$ in
the Weyl group. By `dualAction_weyl_dualCentre`, $w_\sigma$ fixes $\kappa$.
Cancelling its action shows that $s(\sigma)$ fixes $\kappa$ exactly when
$a(\sigma)$ does. The latter condition reads
$\kappa(\rho(\sigma^{-1})y)=\kappa(y)$ for every $y$. Replacing $\sigma$
by its inverse gives the fixed character condition for $\rho$.
This proves `mem_pinnedFixedCentre_iff`.

## Descent of characters

`isPinnedComparison_of_surjective` takes a surjective equivariant map
$f:Y\to M$ with kernel the integral span of the coroots. Pullback takes a
fixed character of $M$ to a fixed character of $Y$ trivial on the coroots,
hence to the pinned fixed centre by the preceding test. Surjectivity of
$f$ gives injectivity of pullback by `fixedDualPullback_injective`.

Conversely, `exists_fixedDual_lift` regards $\kappa$ in the pinned fixed
centre as a $\mathbb Z$-linear map to `Additive ℂˣ`. Its kernel contains
every coroot, so `Submodule.span_le` puts $\ker f$ in that kernel.
`LinearMap.liftOfSurjective` produces a character $\chi$ of $M$ with
$\chi(f(y))=\kappa(y)$. For $x=f(y)$, equivariance and invariance give

$$
\chi(\sigma x)=\chi(f(\rho(\sigma)y))=\kappa(\rho(\sigma)y)=\kappa(y)=\chi(x).
$$

This works on all of $M$, including any torsion in the integral quotient.
The resulting equivalence $e$ is unique since its prescribed underlying
characters determine every value.

## Topology and components

Both topologies are induced by evaluation. The coordinates of $e$ are
those of `fixedDualPullback`, so `continuous_fixedDualPullback` gives
continuity. For each $x\in M$ take any lift $y\in Y$. Evaluation of
$e^{-1}(z)$ at $x$ is evaluation of $z$ at $y$, which proves continuity
of the inverse coordinate by coordinate.

In `existsUnique_pinnedComponents`, continuity in both directions shows
that $e$ carries the connected component of the identity onto the
connected component of the identity. `QuotientGroup.congr` gives an
isomorphism on the quotients. Its value on the class of $\chi$ is the
class of $e(\chi)$, which determines the isomorphism by surjectivity of
the quotient map.

## Geometric specialization

For the given Galois pinning data $d$, take $a$ to be `d.galoisAction`
and $s$ to be `pinningStar d`. The coweight formula holds by definition
for `torusAction`, and `d.exists_weyl_mul_galoisAction_eq_starAction`
supplies the Weyl correction. Applying `MaximalTorusQuotientStatement` to
`TorusFundamentalStatement` and the maximal torus gives surjectivity of
`torusFundamentalMap`. Taking `d.rootDatum` with `d.isRootDatum` gives
its precise kernel. Pullback along this map is `fixedCentreRestriction`
by definition, so the general comparison has the required coordinates.

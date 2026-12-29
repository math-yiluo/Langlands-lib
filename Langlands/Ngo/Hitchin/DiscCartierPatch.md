# Cartier patching at a single marked point

`NeutralKernel.Support.Disc.cartier` verifies the geometric hypotheses of
[`IsCartierPatch`](../../GroupScheme/TorsorCartierPatch.md) for the disc at
$v$, the complement of $v$ and their punctured overlap. This specializes
the second truncation argument of
[`FamilyDiscPatchProof`](../FamilyDiscPatchProof.md) to a single rational
mark on the original curve. The field need not be perfect.

The centre $s$ of the disc is a section of the smooth curve $X$ of relative
dimension one. Its kernel ideal $I$ is invertible and has support $\{v\}$.
Let $J$ be its extension to $k[[t]]$. The constant coefficient map cuts
out the centre on the disc, so $J\subseteq(t)$. If $J\subseteq(t^2)$, the
second truncation would factor through $s$. The coordinate makes the map
from this truncation into $X$ a closed immersion. Hence its factor into
$\operatorname{Spec} k$ would also be a closed immersion. Its ring would
be formally unramified and of finite type over the field, hence reduced.
The class of $t$ is nonzero and has square zero, a contradiction. It follows
that $J$ contains some $tw$ with $w$ a unit, proving $J=(t)$.

Multiplication by $t$ is injective. Thus the pulled back ideal remains
invertible, and its closed subscheme is the zero section of the disc.
`centre_iso` identifies this section with the original divisor by the
pullback criterion for closed immersions. The disc map is affine because
its source is affine and the curve is separated over the field. Finally,
localizing at $t$ identifies the puncture with the open complement of the
zero section. Equality of the open subsets gives the required pullback
square for the overlap.

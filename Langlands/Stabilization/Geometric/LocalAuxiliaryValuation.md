# Valuation fibres on an auxiliary extension

In Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 28–30, almost compactness uses compact support along height
fibres. For the auxiliary target of (3.2′), write $\pi:J(F)\to H(F)$
for the projection and $i:C(F)\to J(F)$ for the inclusion of its
central kernel. The full height on $J(F)$ and the height pulled back
from $H(F)$ play different roles in this support condition.

## Comparison

`fullValuation` and `baseValuation` are the `ordinaryChart` heights
of $J$ and $H$. Both groups are connected reductive by the
quasi-split hypotheses on the extension. `projectedValuation` is
the pullback of `baseValuation`. These charts take the actual
rational valuation image in lattice coordinates with origin zero.
Their kernels are the common kernels of the absolute values of the
rational characters by `Ordinary.Spectral.ordinaryChart_kernel`.
Thus their fibres are the simultaneous level sets of those absolute
values, equivalently of their logarithms.

`valuation_comparison` proves `FiniteComparison` for the full height
$D$ and the projected height $d$. It gives the following three facts.

* Equality of full heights implies equality of projected heights.
  Indeed, every rational character downstairs pulls back to one upstairs.
* For each $b$ there is a finite set $S_b$ of full heights such that
  every $x$ with $d(x)=b$ admits a $c\in C(F)$ with
  $D(i(c)x)\in S_b$.
* The intersection of the kernel with each full height fibre is compact.

The second assertion allows several classes modulo the heights of the
kernel. It makes no saturation assumption on the image of those heights.

## Proof of finiteness

`finite_central_cover` uses a split component of $J$. Restriction of
rational characters to it is injective by `centralSplitTorusCharacter`
and `characterRestrict_injective_of_centralSplitTorusCharacter`.
`RenardCartan.finiteIndex_splitValuationImage_of_injective` and
`finite_rationalCentralQuotient` then give a finite set of representatives
$r$ such that each $x$ can be written $r k z$ with $D(k)=0$ and
$z$ central in $J(F)$.

For fixed $r$ and $b$, the element $\pi(z)$ is central by surjectivity
and has base height $b-d(r)$. These points lie in a compact set by
`compact_central_valuation_fibre` downstairs. `compact_lifts` covers
this set by the projections of interiors of compact neighbourhoods
upstairs, using openness and surjectivity, and takes a finite subcover.
Thus some $y$ in a fixed compact set has $\pi(y)=\pi(z)$. Write
$y z^{-1}=i(c)$. Additivity gives $D(i(c)x)=D(ry)$.
The latter heights form a finite set by local constancy on a compact
set (`finite_height_image`). Taking the finite union over $r$ proves
the assertion.

Finally, `compact_valuation_kernel` applies the central fibre theorem
upstairs to the closed kernel. `compact_valuation_fibre` gives the same
conclusion for the full inverse image of any closed subgroup downstairs
whose inverse image is central. These are statements about the two
valuation charts. They do not assume or construct a parametrization of
stable classes.

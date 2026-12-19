# A convergent comparison of GL₃ truncations with a nonfixed parameter

`Langlands.Endoscopy.Truncation.pinnedRankThree` proves
`PinnedRankThreeStatement` from [`PinnedRankThree`](PinnedRankThree.md).
Fix a number field $F$ and $G=\mathrm{GL}_3$ over $F$, with the diagonal
torus, the upper minimal parabolic and the standard adelic compact. Write
$\theta$ for the pinned involution of AGIKMS §1.4, p. 18 (inverse transpose,
reversal of both indices and conjugation by the alternating diagonal), and
$\sigma=-w_0$ for `reverseParameter F 3`. The truncation operator
$\Lambda^T$ and its hatted cutoffs follow Arthur, *A trace formula for
reductive groups I*, §1, pp. 915–917, and §5, p. 936.

## The reduction

`pinnedRankThree_of` derives the statement from two hypotheses:

* `PinnedHeightStatement`: the pinned involution carries the upper Iwasawa
  height $H$ to $\sigma\circ H$;
* `PinnedEquivarianceStatement`: for a pinned involution reversing the
  standard blocks, truncation at the standard compact satisfies the
  equivariance law `Equivariant` with parameter map $\sigma$.

`pinnedRankThree` discharges both: the height comparison is `pinnedHeight`,
proved in [`PinnedHeightProof`](PinnedHeightProof.md), and the equivariance
comparison is the second component of `pinnedTransport`, proved in
[`PinnedEquivarianceProof`](PinnedEquivarianceProof.md). The cone comparison
used below is `pinnedCone`, proved in [`PinnedConeProof`](PinnedConeProof.md).

The involution is the one supplied by `pinnedBlocks` (in
[`PinnedBlocksProof`](PinnedBlocksProof.md)) over the ring $F$ in rank $3$.
It satisfies `IsPinned` and `ReversesBlocks`. Given a relative root
reflection datum $D$ and $r\in\mathbb R$, the proof takes the point $x$ and
the parameter $T$ produced by `pinned_three_cutoffs` from `pinnedCone` and the
height comparison. Writing $\varpi_a,\varpi_b$ for the fundamental weights
of the simple roots $a=e_0-e_1$ and $b=e_1-e_2$, they satisfy
$$
 \varpi_a(T)=r+2,\quad \varpi_b(T)=r,\quad
 \varpi_a(H(x))=\varpi_b(H(x))=r+1,\quad \sigma T\ne T.
$$
The parameter is not fixed because $\sigma=-w_0$ exchanges the two weight
coordinates: $\varpi_a(\sigma T)=\varpi_b(T)=r\ne r+2=\varpi_a(T)$. The same
witnesses give the three values of the maximal-parabolic summands
$$
 \kappa_{\{a\}}(T,x)=1,\qquad
 \kappa_{\{b\}}(\sigma T,\theta x)=1,\qquad
 \kappa_{\{b\}}(T,\theta x)=0 .
$$
These are the first eight conjuncts of the statement.

## Convergence and the full equality

The remaining three conjuncts come from the equivariance law, applied with
`isConnectedReductive_generalLinear F (Fin 3)` giving smoothness and hence
local finite type. The law is specialized to

* the trivial character $\omega=1$, which is continuous, trivial on $G(F)$
  and trivial on every standard unipotent radical;
* the rational element $d=1$ and the translate $a=1$;
* the constant function $1$, which is left invariant under $G(F)$,
  measurable and bounded on compact sets, so it satisfies
  `IsLocallyBoundedInvariant`;
* the parameter $T$ and the point $x$ above.

With these choices the pointwise rational pullback
`RationalPullback.action` of the constant function is again the constant
function $1$, the translated function $y\mapsto 1(y\,\theta(1))$ is the
constant $1$, and the multiplier $\omega(\theta(x\cdot 1))$ is $1$. The proof
unfolds `action` and simplifies with `MonoidHom.one_apply` and
`Circle.coe_one`. The first three outputs of the law then read
$$
 \text{ConvergesAt}(T,1,x),\qquad
 \text{ConvergesAt}(\sigma T,1,\theta x),\qquad
 (\Lambda^T 1)(x)=(\Lambda^{\sigma T}1)(\theta x).
$$
`ConvergesAt` contains integrability of every standard constant term and the
finiteness of the rational cosets with nonzero cutoff for each standard
parabolic, so both truncated sums are finite sums of convergent terms.

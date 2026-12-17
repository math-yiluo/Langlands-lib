# Product operators for split averages

Let $q:G\times B\to Y$ be a proper surjective group homomorphism and let
$e:Y\simeq P\times M$ be an isomorphism of topological groups. Use Haar
measures $\mu,\nu$ for $G,B$ and $\alpha,\delta$ for $P,M$. Relative to
one reference Haar measure $\eta$ on $Y$, write

$$
 q_*(\mu\times\nu)=s\eta,\qquad (e^{-1})_*(\alpha\times\delta)=t\eta.
$$

`ProductAssembly.splitScale` is $tc^{-1}/s$ for the split normalization $c$.
`splitScale_ne_zero` uses positivity of both Haar factors when $c\ne 0$.
`splitAction` pulls an isometric representation of $M$ back to $Y$ by
$y\mapsto (e(y))_2$ as bounded linear maps. Strong continuity pulls back
along the same coordinate.

Suppose $k$ is continuous of compact support and $k(q(g,b))=a(g)d(b)$
with both factors integrable. `Factors.split_operator` expresses
`kpTraceSplitOperator` for $k$ as $tc^{-1}/s$ times the finite action of
$d$ composed with the archimedean action of $a$. This is a consequence of
two integral identities in the Library. Evaluate on a vector and use
`kpTraceSplitOperator.full` to obtain $tc^{-1}$ times the full integral.
`ProductAssembly.product_integral` identifies the composition on the same
vector with $s$ times that integral. Positivity of $s$ permits cancellation.
This calculation applies to individual tests without a convolution power
assumption on $a$.

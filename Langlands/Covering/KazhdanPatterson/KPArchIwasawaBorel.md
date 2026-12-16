# Integration in positive diagonal and unipotent coordinates

For $G=\mathrm{GL}_k(\mathbb C)$, let $N$ be the upper unipotent subgroup,
$K$ the unitary subgroup and $a_t$ the diagonal matrix with entries
$\exp(t_i)$ for $t\in\mathbb R^k$. In `Langlands.KazhdanPatterson.KPArchRadial`,
`exists_integral_torusUnipotent` gives, for Haar measures $\mu$ on $G$
and $\nu$ on $N$ with $\nu$ sigma-finite, a constant $c>0$ such that
\[
 \int_G F(g)\,d\mu(g) = c\int_{\mathbb R^k\times N} F(a_t u)\,d(t,u)
\]
for every continuous complex-valued right $K$-invariant $F$. The measure
on the right is Lebesgue measure times $\nu$. The formula uses the total
Bochner integral with the convention of zero for nonintegrable functions.

The coordinate change is derived from `ComplexLocalIwasawa`, which
factors $g$ as $u a_t k$. `positiveBorel` is the subgroup preserving the
unitary factor under left multiplication. It is closed and consists of
elements whose own unitary factor is the identity. The projection
`borelProjection` along the right unitary factor is continuous and left
equivariant under this subgroup. Preimages of compact sets are closed
subsets of their products with the compact unitary group. Consequently
the pushforward of $\mu$ is finite on compacts, positive on nonempty open
sets and left invariant.

`torusUnipotentHomeomorph` parametrizes the same subgroup by $(t,u)\mapsto a_t u$,
moving the diagonal past the unipotent factor. Left multiplication by
$a_s v$ sends these coordinates to $(s+t,(a_t^{-1}v a_t)u)$. Translation
in the first coordinate preserves Lebesgue measure, and for each fixed $t$
the translation in the second preserves $\nu$. The skew product therefore
preserves the product measure, whose image is another Haar measure. Haar
uniqueness gives the positive factor. Right unitary invariance allows the
integrand to be recovered from its restriction to the positive Borel.

# The constant cyclic normalization sequence

For a finite surjective morphism $\nu:Y\to X$, the constant cyclic sheaf
embeds in the direct image of the constant cyclic sheaf on $Y$. The
abelian sheaf `normalizationEtaleQuotient` is the cokernel of that map.
The comparison for finite base change shows that this cokernel vanishes
on an open over which $\nu$ is an isomorphism.

When $X$ is a curve over an algebraically closed field and the open is
dense, the cokernel is supported at finitely many closed points and its
first cohomology vanishes. The first five terms of the long exact sequence
give `normalizationEtale_card_formula`. Multiplying cardinalities of
kernels and images at the three interior terms gives the identity.
Cohomology of finite direct image identifies the terms from the direct
image with constant cohomology on $Y$.

At a geometric point with $r$ branches the stalk is the quotient of
$(\mathbf Z/n\mathbf Z)^r$ by the diagonal. Differences from a chosen
branch compute its order $n^{r-1}$. The case of an empty fibre gives the
trivial group. Sections on the finite closed complement are the product
of the geometric stalks there. `card_sheafH_zero_normalizationEtaleQuotient`
records the resulting exponent as a sum over that complement.
[Stacks Project, Tag 0C20](https://stacks.math.columbia.edu/tag/0C20),
[Stacks Project, Tag 0CE6](https://stacks.math.columbia.edu/tag/0CE6)

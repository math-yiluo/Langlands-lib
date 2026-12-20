# The boundary condition for lisse perverse sheaves

Let $X$ be a smooth irreducible affine scheme of relative dimension $d$ and
finite type over a finite field or its algebraic closure. Assume $\ell$ is
invertible on $X$. For every nonempty open immersion $j:U\hookrightarrow X$,
`LisseBoundaryStatement` gives `NoBoundary` for a middle perverse sheaf $K$
whose ordinary cohomology sheaves are lisse. Thus if a perverse sheaf $A$
restricts to zero on $U$, every morphism $A\to K$ and every morphism
$K\to A$ vanishes. In particular $K$ has no nonzero subobject or quotient
supported on the complement.

This is the boundary characterization of the intermediate extension in
Beilinson, Bernstein and Deligne, *Faisceaux pervers* (1982), Lemma 4.3.2,
pp. 112–113, specialized to the affine case. The lisse cohomology hypothesis
expresses the shifted lisse condition via `LisseHeartStatement`. The
restriction functor uses any witness of `PreservesHeart`, whose existence
is part of `OpenHeartStatement`. The characterization by `NoBoundary` is
encoded in `IsIntermediateExtension`.

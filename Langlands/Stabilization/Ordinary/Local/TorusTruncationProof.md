# Constructing a bounded idèle tensor norm

`torusTruncation` proves `TorusTruncationStatement`. Given an idèle
$x$, assemble $z$ with the infinite component of $x$, the finite
components of $x$ at $S$, and one elsewhere. It belongs to the subgroup
of $S$-unit idèles and $z^{-1}x$ is one at all the retained places.
The support hypothesis and additivity therefore give
$b(N(z\otimes d))=b(N(x\otimes d))$.

Consider a place $w$ over a place outside $V$ which does not split
completely. Expand the norm. For each Galois automorphism $\sigma$,
the valuation at $w$ on $\sigma z$ reads the valuation at the transported
place on $z$. Its place downstairs is unchanged, so it is outside $S$.
The valuation exponent is zero. Applying the valuation map on the first
tensor factor thus kills every summand of the norm.

For $x$ a principal idèle, equivariance of principal inclusion and
`Rep.norm_comm` identify its pure tensor norm with the principal image
of the rational norm. This gives the required witness for a rational
pure tensor. For a sum of tensors, add the witnesses and use additivity
of both coordinate maps. Tensor induction finishes the proof.

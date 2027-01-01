# Inner covariance in the transverse variables

In this module `WithNorm` and `WithScalars` let the normed space and Lie
algebra use the same addition and scalar action. No bound on the bracket
is assumed. Subalgebras carry the induced norm. Let $Y=P\oplus H$ be an
orthogonal direct sum, with $H$ a Lie subalgebra commuting with the base
point $s$. The result `inner` deduces `InnerGerm` on $H$ from global
`InnerActions` and the linear box comparison in the coordinates $s+p+y$.

For small $x\in H$ the given automorphism is the exponential of the
adjoint by evaluation of the convergent operator series. It fixes $s$ and
preserves $H$ by the same series and closedness. Restriction gives the
exponential series inside $H$, as is seen by applying the inclusion to its
partial sums. For a triple in $H$ the ambient weight action preserves $H$
by `weight_stable`, fixes $s$ by weight zero and restricts to the required
weight action. These automorphisms preserve the ambient form by
`inner_preserves` and `triple_preserves`. Finite dimensionality gives
surjectivity on $H$, then preservation of $P=H^\perp$ and surjectivity
on $P$. The determinant on $P$ squares to one by nondegeneracy of the
restricted form, so Haar change of variables has factor one.

The result `exp_norm` works after any fixed linear change of coordinates.
By continuity the conjugated exponential differs from the identity by an
operator of norm less than one, hence preserves norms by the ultrametric
inequality. For all sufficiently small exponentials, `Boxes.symmetry`
therefore uses just the unit ball indicator on $P$ and gives a single
neighborhood on $H$. For each triple action we use its own pullback of
that indicator. The multiplier is inherited unchanged in both cases.

# Injectivity after extending to fields

Let $U\subseteq S$ and $V\subseteq y^{-1}U$ be affine with coordinate rings
$R$ and $A$, and let $B$ be the ring of the affine inverse image of $V$ under
a finite surjective $\xi$. For the application to the normalization quotient,
we need the injectivity of $K\otimes_R A\to K\otimes_R B$ for every field
$K$ over $R$.

`reduced_tensor` proves that $K\otimes_R A$ is reduced if $y$ is geometrically
reduced. Its spectrum is the pullback of the affine chart over $U$ to
$\operatorname{Spec} K$. The chart of $U$ maps monomorphically to $S$, so
this pullback is also the pullback over $S$. The resulting morphism into
$Y\times_S\operatorname{Spec} K$ is an open immersion by cancellation of
pullback squares. Reducedness descends to this open subscheme.

`surjective_spec_app` identifies the map of affine schemes induced by
$A\to B$ as a base change of $\xi$. In `injective_tensor` the two tensor
product squares on spectra give, by cancellation, a pullback square for
the induced map on tensor products. Surjectivity therefore persists on
spectra. Density of the image bounds the ring kernel by the nilradical,
which vanishes by reducedness. This yields the injectivity of the underlying
tensored linear map used in [Algebra](Algebra.md).

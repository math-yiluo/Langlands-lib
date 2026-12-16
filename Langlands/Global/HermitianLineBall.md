# Haar volume in real line coordinates

Let the invertible real coefficient $b$ intertwine the involutions as in
`IsFrameLineTwist`. For a basis $\beta$ of the original real skew space,
`lineBasis` is the basis $\beta'$ obtained by left multiplication by $b^{-1}$.
The domain of `lineExp` in these coordinates is $\mathbb R^n$ with the sup norm.

`lineExp_image` identifies the image of the radius $r$ ball with the
exponential box for $\beta'$. For a locally finite measure of exponential
density $c$ with respect to a bilinear form $T$, `lineExp_volume` gives

$$
\lim_{r\downarrow 0}\frac{\mu(\operatorname{lineExp}(B_r))}{r^n}
 =2^n c\sqrt{|\det(T(\beta'_i,\beta'_j))|}.
$$

The image lies in a finite-mass neighborhood for sufficiently small $r$ by
`lineExp_nhds`. The limit follows from `HasExponentialDensity.tendsto_basis`
by converting side length $2r$ to radius $r$.

For a simple rational algebra `exists_lineHaar` applies
`exists_normalizedExponentialHaar` to the nondegenerate real skew trace form.
Multiplying this measure by the reciprocal square root of the absolute
Gram determinant gives a Haar measure with leading coefficient $2^n$.
The density in the trace normalization is recorded along with the limit.

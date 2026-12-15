# Real split transfer on matrices

`halfTransfer` is a scalar transform of a test on $\mathrm{GL}_2(\mathbb{k})$ for an `RCLike` field. The split integral identity uses the real case `RCLike.I = 0`. Write $r=\sqrt{|\det g|}$, $x=g/r$, $t=\operatorname{Re}\operatorname{tr}x$ and let $d$ be `distanceParam g` from `KPArchRadialTransfer`. Put $L=2\cosh(d/2)$. The transform is
$$
 \frac{\sqrt{L+t}}{2L} f(\operatorname{radialRep}(1/2,g)).
$$
The positive denominator and continuity of the Cartan and trace parameters give continuity when $f$ is continuous. Its support lies in the support of `radialTransfer 2 f` because the latter uses a nonzero weight at the same representative. Thus it preserves compact support.

The formula comes from the half-angle change of variables in `KPArchHalfAngle`. The hyperbolic double-angle identity gives $L^2=\operatorname{excess}(x)+4$. For real matrices with $\det x=1$, expansion using the determinant gives $L^2=t^2+w^2$, where $w=x_{12}-x_{21}$. Thus `halfTransfer_polar` identifies the result with `halfProfile` on the radial profile at central coordinate $(\log r)/2$.

On `triangle` with diagonal $a^2,b^2$ and normalized coordinate $z$, the positive central scale is $|a||b|$, $w=\operatorname{Re} z$ and $t=2\cosh(\log(|a|/|b|))$. For any additive Haar measure on the real field, `halfProfile_split_real` uses evenness, real dimension one and `halfProfile_integral`. Applying it to these parameters and using `eq_profile` and `excess_triangle` proves `integral_triangle_halfTransfer` for every bi-unitary invariant $f$. The resulting integral is that of $f$ on the triangle with diagonal $a,b$. This calculation concerns scalar tests before a choice of lift on a real cover.

# Large real dilations of adelic frame tests

`adelicFrameDilation` sends an adelic test $\Phi$ to
$$ (x,x_f)\longmapsto t^{3d}\Phi(tx,x_f),\qquad d=\dim_{\mathbb R}\operatorname{Skew}(B_{\mathbb R}). $$
This extends `frameDilation` by leaving the finite components alone. The normalization is the square root of the real Jacobian for a second-kind involution on a simple algebra.

Suppose the finite measures are concentrated on their prescribed levels and the corresponding real box projection has temperate growth. For a compact real Schwartz family $K$, `frameMeasureSum_dilation_norm_bound` gives integrability and a uniform bound on the integral of the absolute value of each normalized dilation of $\varphi\in K$ for $t\ge 1$. The proof uses `exists_frameMeasureSum_decomposition` to separate the zero level. On the remainder, the norm has a positive lower bound, so `integral_dilation_bound` absorbs the whole power of $t$. On the zero level, apply `integral_frameMeasure_zero_bound` to the complexification of $|\varphi|$ and bound its undilated integral by the compact family estimate with exponent zero.

`adelicFrameDilation_bound` bounds the norm of the adelic integral for every $\Phi$ dominated in norm by the absolute value of the box test of some $\varphi\in K$. The pointwise majorant after dilation is the dilated absolute value at infinity times the same box indicator. Its integral equals the real integral by `map_restrict_adelicFrameMeasure`.

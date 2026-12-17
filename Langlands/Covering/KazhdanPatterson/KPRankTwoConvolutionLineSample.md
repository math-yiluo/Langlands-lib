# Local square estimates for sampled induced convolutions

`convolutionLineKernel` expresses the induced convolution sampled at $y$ and complex parameter $z\lambda$ as the transform against
$$
 k(z,x)=f(y^{-1}x)\exp\left(z\langle \lambda,H(x)-H(y)\rangle\right).
$$
Indeed, `sampleTransform_convolutionLineKernel` uses left invariance of Haar measure to substitute $x=yg$ and `inducedRightTranslate_eq_mul_exp_sub` to identify the exponential factor.

For a continuous compactly supported test, the kernel is jointly continuous by continuity of the Iwasawa height and of evaluation against the fixed parameter. It is entire in $z$ and vanishes outside the translate by $y$ of the closed support of $f$. Hence `LocalBessel.inducedConvolution` applies `LocalBessel.sample` to give `SquareLocal` for the evaluations with $z$ real.

`LocalBessel.sampledCoordinates` allows any fixed finite linear combination of such evaluations with extra factors $\omega_i(y_r)$ of modulus one, depending on the family index and sampling point. This follows from closure of `SquareLocal` under bounded scalar multiplication and finite sums. For addition, two majorants $B_i,C_i$ give the majorant $B_i+C_i$ whose square is at most $2(B_i^2+C_i^2)$.

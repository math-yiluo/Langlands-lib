# The normalized complex Abel transform

For $t\in\mathbb R^k$ let $a_i=e^{t_i}$, $a_t=\operatorname{diag}(a_i)$,
and let $u(z)$ be upper unipotent with entries $z$ above the diagonal.
`abelTransform` of a function on $\mathrm{GL}_k(\mathbb C)$ is
$$\mathcal A F(t)=j(t)\int F(a_tu(z))\,dz,\qquad
j(t)=\frac{|\prod_{i<j}a_i|^2}{|\prod_i a_i|^{k-1}}.$$
Here $dz$ is product Lebesgue measure. Its image `unipotentVolume` under
$u$ is Haar by `upperEntryProductMeasure_isHaar`.

`abelTransform_restrict` identifies this expression on restrictions of
matrix functions with `abelIntegral` at the diagonal $a$. Indeed the
strictly upper entries become $a_i z_{ij}$. In `integral_coordinate_mul`
the determinant over the reals of a complex diagonal linear map is the
squared absolute value of the product of its coefficients. The proof uses
the change of Haar measure under linear maps and the closed embedding of
the injective map. Thus the numerator in $j$ accounts for all upper
entries and the denominator supplies the normalization in `abelIntegral`.

`exists_abelTransform_convolution` applies `exists_unipotentAverage_convolution`
with `unipotentVolume`. For Haar measure $\mu$ on the group there is a
fixed $c>0$ with
$$\mathcal A(F *_\mu H)(t)=c\int\mathcal A F(s)\mathcal A H(t-s)\,ds.$$
Here $F,H$ are continuous and compactly supported, $F$ is invariant under
right unitary multiplication and $H$ under left unitary multiplication.
The character identity $j(t)=j(s)j(t-s)$ lets the normalizing factor pass
through the integral and split between the two averages.

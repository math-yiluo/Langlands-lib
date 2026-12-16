# Complex unipotent averages and convolution

For $G=\mathrm{GL}_k(\mathbb C)$ let $N$ be the upper unipotent group,
$K=U(k)$, and $a_t=\operatorname{diag}(e^{t_i})$. For Haar measures
$\mu$ on $G$ and $\nu$ on $N$, `unipotentAverage` is
$$J_\nu F(t)=\int_N F(a_t u)\,d\nu(u).$$

`exists_unipotentAverage_convolution` proves that for a fixed $c>0$
depending on the measures,
$$J_\nu(F *_\mu H)(t)=c\int_{\mathbb R^k}J_\nu F(s) J_\nu H(t-s)\,ds.$$
The functions are complex-valued, continuous and compactly supported,
with $F$ right $K$-invariant and $H$ left $K$-invariant. The statement
assumes $\nu$ is $\sigma$-finite.

This follows from the diagonal-first integration formula in
`KPArchIwasawaBorel`. For fixed $u$, the integrand
$F(y)H(y^{-1}a_tu)$ is right $K$-invariant in $y$. Write $y=a_sv$.
To justify Fubini, take the product of the compact supports of $F,H$
and map $(y,z)$ to the unipotent coordinate of $yz$ together with both
triangular coordinates of $y$. These coordinates are continuous via the
Iwasawa projection. The compact image contains the support in $(u,s,v)$,
as seen by taking $z=y^{-1}a_tu$. Finally,
$$y^{-1}a_tu=a_{t-s}(a_{s-t}va_{t-s})^{-1}u.$$
Left invariance of $\nu$ therefore removes the translation in the inner
$u$ integral. The remaining $v$ integral gives the first unipotent average.

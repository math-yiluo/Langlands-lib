# Complex root convolution on the compact group

For $K=\mathrm{SU}(2)$ put

$$
c(z)=\frac{1}{\sqrt{1+|z|^2}}
\begin{pmatrix}1&z\\-\bar z&1\end{pmatrix}.
$$

`chart` is this continuous compact matrix. `convolution` defines the operator studied here by a Bochner integral in $C(K,\mathbb C)$. For $\Re s>0$, `convolution_apply` gives

$$
(T_s f)(k)=2\int_{\mathbb C}(1+|z|^2)^{-s-1} f(c(z)^{-1}k)\,d^2z.
$$

For any Haar measure $\mu$ on $K$, any continuous $f$, and any polarized power $P=P_{v,p,q}$ of `ArchimedeanWallComplexTests`, `pairing_convolution` proves for $\Re s>0$ and $\Im s\ne 0$ that

$$
\int_K P(k)(T_s f)(k)\,d\mu(k)
=E(p,q,s)\int_K P(k) f(k)\,d\mu(k).
$$

Here $E$ is `ComplexKernel.eigenvalue`. This is an internal computation for the compact model of the complex rank-one integral. Identifying the given Weyl integral with this convolution requires its group and measure coordinates.

## Proof

The determinant and adjugate verify that $c(z)$ lies in $K$. Translation is continuous in the uniform topology and does not increase the uniform norm. The radial weight is integrable by the degree-zero case of `integrable_radial`, which bounds the norm integral for each translated function. Evaluation commutes with this Bochner integral.

By left invariance the bilinear pairing transfers translation by $c(z)^{-1}$ on $f$ to translation by $c(z)$ on the test. Applied to the column $kv$, this matrix produces exactly the two affine components in `integral_radial`. Hence the integrated translated test is $E(p,q,s)P$. Commuting the continuous linear pairing with the integral gives the identity.

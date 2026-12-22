# A Fourier coefficient of a convolution by finite differences

AGIKMS, arXiv:2410.13504v3, §2.6, pp. 52–53, describes the reduction to rank one over the archimedean fields. The split calculation in §2.7, Proposition 2.7.3, motivates the convolution below. The finite difference argument is a way to use the Tate functional equation in an archimedean root coordinate. It does not require the kernel to be integrable at infinity.

Let $V$ be a finite-dimensional real vector space, $\mu$ a translation-invariant measure as in the theorem, and $\psi$ a symmetric unitary character pairing smooth in the second variable. Write $\widehat f(y)=\int f(x)\psi(x,y)\,d\mu(x)$. `Pairing.Represents` requires a locally integrable density $M$ and the identity

$$\int K(x)\widehat f(x)\,d\mu(x)=\int f(y)M(y)\,d\mu(y)$$

for every smooth compactly supported $f$, including integrability of the left integrand.

Put $D_t K(x)=K(x)-K(x-t)$. If $D_t K$ is integrable, `transform_difference` proves that $\widehat{D_t K}(y)=(1-\psi(t,y))M(y)$ throughout any open set where $M$ is continuous. To see this, apply the identity to $f$ and $f\psi(t,\cdot)$ and translate the second integral. Fubini gives equality against test functions, hence almost everywhere. Continuity of the transform by domination and positivity of the measure on open sets give pointwise equality.

Suppose $f$ is integrable and $g(b)=\int K(x) f(b-x)\,d\mu(x)$ converges absolutely for each $b$. Translating $x$ gives $D_tg=(D_tK)*f$. Thus $D_tg$ is integrable. Multiplicativity of the Fourier transform of this convolution and cancellation at $\psi(t,y)\ne1$ give `regularized_convolution`,

$$\frac{\widehat{D_tg}(y)}{1-\psi(t,y)}=M(y)\widehat f(y).$$

The density identity, integrability of the kernel difference and identification of the regularized value with any continued functional remain inputs for applications.

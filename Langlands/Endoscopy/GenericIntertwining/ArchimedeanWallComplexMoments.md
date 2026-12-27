# Complex wall integrals on mixed powers

This is an internal integral calculation for the complex root in the normalization of AGIKMS, Appendix A.6, p. 151. With $r=\sqrt{1+|z|^2}$, the two affine expressions $(a+bz)/r$ and $(b-a\bar z)/r$ are the components obtained by applying a special unitary matrix to $(a,b)$. For all complex $a,b$ and natural $p,q$, `integrable_radial` proves integrability when $\Re s>0$. For $\Re s>0$ and $\Im s\ne0$, `integral_radial` gives

$$
2\int_{\mathbb C}(1+|z|^2)^{-s-1}
  \left(\frac{a+bz}{r}\right)^p \left(\frac{b-a\bar z}{r}\right)^q\,d^2z
 = E(p,q,s)a^p b^q,
$$

where $d^2z$ is planar volume and $E$ is `ComplexKernel.eigenvalue` from `ArchimedeanWallComplexScalar`.

## Calculation

The auxiliary integrand `mixed` is $z^i(a+bz)^p(b-a\bar z)^q(1+|z|^2)^{-t-1}$. Denote its integral by $I(i,p,q,t)$. Binomial expansion in the conjugate variable followed by induction on $p$ proves integrability for $i+p+q<2\Re t$. At $p=0$ only the term with conjugate degree $i$ survives by `ComplexRankOneMoments.moment_eq_zero_of_ne`.

The diagonal beta formula `moment_diag_mul_Gamma` and the Gamma recurrence give the shift of consecutive diagonal moments. Multiplying by the binomial coefficients gives

$$
t I(i+1,p,q+1,t)=-a(q+1) I(i,p,q,t-1)
$$

for $p=0$ and $i+p+q+2<2\Re t$. Expansion of one factor $a+bz$ propagates this identity to all $p$. In particular, the shift at $i=0$ and the same expansion give the recurrence of `momentScalar` after accounting for the factors of $a$ and $b$. The cases $p=0$ and $q=0$ follow from the constant moment. Induction proves `integral_mixed` at $i=0$ for nonreal $t$ in the convergence region. Substituting $t=s+(p+q)/2$ absorbs the two powers of the radius, and doubling planar volume gives the stated identity.

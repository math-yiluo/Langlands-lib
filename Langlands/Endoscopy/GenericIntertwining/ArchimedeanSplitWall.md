# Whittaker preservation on a regularized split wall

This is a consequence of the split calculation for AGIKMS v3, Theorem 1.8.1, p. 27 and §2.6, pp. 52–53, using the normalization conventions of §1.7, pp. 24–25 and Appendix A.6, p. 151. It treats a minimal pair with the full split chart, an irreducible unitary inducing representation and a nonzero continuous inducing form with the prescribed compact character. The character datum has radial exponent zero. The measure scale $c>0$ satisfies $c^2=|a|$ over the reals or $c=\|a\|$ over the complex numbers for the chosen additive character parameter $a$.

Let $H$ be the diagonal direction and set `wallVector` equal to $K=H/r$ for real $r>0$. The projection homeomorphism and the radical coordinates put every quotient point in the scope of `quotient_height`. Its height is a multiple of $H$, hence of $K$. A positive functional with value two on $H$ shows $K\ne 0$. At $x(H)=0$, `crossing` is the line $\nu(z)=x+z\,\mathrm{wallDirection}(K)$, so $\nu(z)(K)=z$ and $\nu(z)(H)=rz$.

For a continuation $J$ with the chart quotient measure, `RegularizedGrade` asks that $U$ regularize the saturated family multiplied by `arthur` of the single grade evaluated at the wall coordinate. The integrability theorem `integrable_weight` on the open half-plane $\Re\nu(H)>0$ forces this saturated continuation of the unnormalized operator to realize the integral there. If $0<r<4$, $z=1/4$ lies in the strip of the coefficient calculation. `operatorLine_of_wall` uses the preceding integral agreement near that point and `pinned_section` for all the analytic tests and the normalized germ.

Assume `CuspidalJacquetExistence`, the indicated continuation and `RegularizedGrade`. With $r=1$ for `real_wall` and $r=2$ for `complex_wall`, `ArchimedeanSplitLine` then gives `PreservesJacquet` for the pinned operator

$$N_x=\epsilon_A(1/2)\,U(x).$$

This includes nonzero continued Jacquet forms on both models and $\Omega'_{wx}\circ N_x=\Omega_x$. The equation holds for any such integral-normalized families by `PreservesJacquet.equation`. The result concerns the single split grade and base points with $x(H)=0$.

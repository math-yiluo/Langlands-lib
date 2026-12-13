# Reduction of the invariant integral to the Levi group

`Langlands.RealReductive.invariantIntegralLeviReduction` proves `InvariantIntegralLeviReductionStatement`. The formula follows Wallach, *Real Reductive Groups I* (1988), 7.4.8 (2), Lemma 7.4.9 and 7.4.10 (1)–(2), pp. 248–250, and Knapp, *Representation Theory of Semisimple Groups* (1986), Lemma 10.17, p. 351. The ρ-cover coordinates remain explicit. The function is continuous, and the orbit function at the given regular element is assumed integrable for the Bochner integral.

Write $h=t\exp Y$, let $x=(h,z)$ and $(t,w)$ be the two cover points, and let $u_Y$ be the constant term of the compact conjugation average restricted to the slice at $Y$. Put $D=|\det((\operatorname{Ad}(h)-1)|_{\mathfrak n})|$. The proof first takes the positive constant $c$ from `exists_cartanOrbitalIntegral_levi_reduction`, before choosing $f$ or $x$. That theorem gives integrability of the Levi orbit function of $u_Y$ and the equality
$$
O_H(f,h)=\frac{c e^{\rho(Y)}}{D}O_T(u_Y,t).
$$
The quotient measure decomposition, Bochner Fubini, and nilradical change of variables establishing this step are described in `CartanLeviOrbitalIntegral`.

For every permitted $w$, `signedWeylDenominator_levi_reduction` gives
$$
\epsilon_G(h)\Delta_G(x)\frac{e^{\rho(Y)}}{D}
=\frac{z e^{-\rho(Y)}}{w}\epsilon_L(t)\Delta_L(t,w).
$$
Here the adapted positive system identifies the nilradical determinant factors, and conjugate pairs and the real-root sign give the absolute values, as detailed in `CartanNilradicalRootDeterminant` and `CartanLeviDenominator`. Unfolding the invariant integrals and substituting the two equalities yields $F_f^H(x)=c(z e^{-\rho(Y)}/w)F_{u_Y}^T(t,w)$.

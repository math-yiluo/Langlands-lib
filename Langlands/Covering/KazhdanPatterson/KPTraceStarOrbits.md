# The quotient measure for central translates of star lifts

`transportOrbitalMeasure` regards a Borel measure on a left quotient as one on the same quotient after an equality of subgroups.

## Why the quotient changes

In `KPHeckeIntegralIdentity`, the integral of a test function at the star lift $x^*$ of $x$ uses $G_x\backslash G$, where $G=\mathrm{GL}_r(F)$. In `HasVanishingNonEllipticCoverOrbitalIntegrals`, the orbital integral at $\delta$ uses $G_{p(\delta)}\backslash G$ for the covering projection $p$. This module identifies the two domains for $\delta=z x^*$ with $z$ central in the cover and $x^n$ regular semisimple. The comparison is motivated by the good elements and matching in Flicker and Kazhdan, *Metaplectic correspondence*, §§3–4, 8 and 18. It treats elements presented in this form, without asserting a classification of good elements.

## Proof and normalization

The inclusion $G_x\subseteq G_{x^n}$ follows by taking powers. For the reverse inclusion, $x$ belongs to $G_{x^n}$ and `BaseChange.commute_of_mem_glCentralizer_of_isRegularSemisimple` makes that centralizer abelian. Now $p(z)$ is central by surjectivity of the projection and is therefore a scalar. Since $p(x^*)=x^n$, scalar invariance gives regular semisimplicity, the same centralizer and the same Weyl factor at $p(\delta)$ as at $x^n$. The theorem `commute_kpTwistedStarMap_of_commute_projection` gives commutation of the section over $G_x$ with $x^*$, and multiplying by $z$ preserves it. This proves `good_center_mul_star`.

Transport along the subgroup equality preserves regularity and right invariance of measures. `coverOrbitalIntegral_transport` unfolds the integral with the chosen quotient representatives. With the subgroups identified both expressions are identical. Thus `HasVanishingNonEllipticCoverOrbitalIntegrals.center_mul_star` gives vanishing on the quotient by $G_x$ when $p(\delta)$ is nonelliptic and the test function satisfies the indicated vanishing hypothesis.

For matching $\varphi,\widetilde\varphi$ at $x,x^*$, suppose $\widetilde\varphi(zg)=b\widetilde\varphi(g)$. Then `KPHeckeIntegralIdentity.center_mul_star` gives
\[
 \Delta(p(\delta))\Phi(\delta,\widetilde\varphi;\nu)
   = b\Delta(x)\Phi(x,\varphi;\nu')
\]
for every regular right-invariant measure $\nu$ on the quotient by $G_{p(\delta)}$, where $\nu'$ is that very measure transported to the quotient by $G_x$. Conjugation leaves $z$ fixed, so the scalar $b$ comes out of the integral. The formula requires only the stated covariance at $z$ and the single Hecke integral identity. For an average with inverse central character the scalar is $\widetilde\omega(z)^{-1}$.

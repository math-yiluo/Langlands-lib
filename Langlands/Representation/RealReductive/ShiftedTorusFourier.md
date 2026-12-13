# Detecting a shifted Fourier coefficient by finite differences

`ShiftedTorusFourier.exists_regular_coefficient` treats a compact group $T$
with probability Haar measure whose continuous circle characters separate
points. Write $e$ for a continuous homomorphism from a real normed vector
space $E$ into $T$, $r$ for a complex-valued real-linear form, and
$F(X)=\exp(-r(X))\varphi(e(X))$ for a smooth function with $\varphi$
continuous on $T$. For a list of directions, `mixed` composes their line
derivatives in the indicated order, the first direction acting last.

If this derivative at zero is nonzero, there is a continuous character
$\chi$ with $\chi(e(X))=\exp(m(X))$ for a real-linear $m$, such that
$\int_T\varphi\chi\ne0$ and $m+r$ is nonzero on each direction.
This sign convention uses the character itself in the integral.

The proof is by induction on the list. With no directions, nonvanishing at
zero and compact Fourier uniqueness give a nonzero coefficient. The
character on the vector space has a linear exponent. For a first
direction $H$, the derivative formed from the remaining list changes
between zero and some $Y=sH$. Smoothness and the derivative subtraction
rule show that the remaining derivative of $F(Y+X)-F(X)$ is nonzero at
zero. Apply induction with periodic factor
$\exp(-r(Y))\varphi(e(Y)t)-\varphi(t)$. Left invariance of Haar measure
multiplies the original coefficient by $\exp(-(r+m)(Y))-1$. Both
factors must be nonzero, which also excludes $(m+r)(H)=0$.

This finite-difference argument supplies the frequency selection needed
for the elliptic Fourier pairing in Wallach, *Real Reductive Groups I*
(1988), §7.7.2, p. 260 and §8.7.3, p. 325. It uses no differentiation of
an infinite Fourier series.

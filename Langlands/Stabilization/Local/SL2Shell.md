# The first split shell for SL₂ over ℚ₃

Use the regular integral of J. Arthur, *The local behaviour of weighted
orbital integrals*, Duke Math. J. 56 (1988), pp. 224, 230–231, 233–234.
It supplies the $J$ term of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VIII.1.9(1), p. 954. The calculation below
specializes these definitions to the untwisted split torus and trivial character.

Take $K=SL_2(\mathbb Z_3)$, $f=1_K$, $t=2$, $\gamma=\operatorname{diag}(t,t^{-1})$.
Normalize $K$ and the integral additive ball to mass one and use a length
coordinate on the height line in which the image of a uniformizer has length
one. Use upper Iwasawa coordinates $n(x)k$ on the torus quotient with
measure $dx\,dk$. This is the choice of quotient measure in the calculation.
The upper height of $n(x)$ is zero. For the opposite height the norm of
the first diagonal entry of the lower triangular factor is $\max(1,|x|)$.
Thus the length of Arthur's interval is $\log_3\max(1,|x|)$.

The Jacobian for $y=(t-t^{-1})x$ is $|t-t^{-1}|$, precisely the square
root of the absolute Weyl discriminant. With this cancellation, `weighted`
uses the off-diagonal coordinate $y$ on the support of the spherical unit.
`ShellStatement` asserts that the gap is nonzero of norm $1/3$, that $K$
is compact open and $f$ is a bi-invariant Schwartz–Bruhat test, and gives
the indicated opposite factorization. It verifies that the support in $y$
is the integral ball and the weight there is the indicator of nonzero
reduction modulo three. The resulting coordinate integral is $2/3$.
The theorem concerns this explicit coordinate formula. It does not prove
a general quotient integration formula or evaluate the invariant correction.

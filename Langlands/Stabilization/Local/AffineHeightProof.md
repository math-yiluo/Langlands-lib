# Translation on the affine height quotient

`Langlands.Stabilization.Local.affineHeightQuotient` proves
`AffineHeightStatement`. This is the coordinate calculation for
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.1, printed p. 935 (PDF p. 375), before (1),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

On that page, $M(F)^1=\ker H$ and the image of $H=H_{\widetilde M}$
acts by translations on $M(F)^1\backslash\widetilde M(F)$. Choosing
$\delta$ identifies this principal homogeneous space with the image.
The proof works over a nonarchimedean local field of characteristic zero
for any group scheme and twisted space in the statement, assuming that
$\operatorname{ad}_\delta$ agrees with $\tau$ on rational points.

## Translation and change of origin

The chart at $\delta$ sends $m$ to $m\delta$. Its inverse in the
definition of `affineHeight` cancels this chart, so the coordinate of
$m\delta$ is $H(m)$, the restriction of the local logarithm to invariant
characters. `exp_localHeight` gives $\exp(H(m)(\chi))=|\chi(m)|_F$ with
the residue normalization. Writing each point as $n\delta$ reduces left
translation to $H(mn)=H(m)+H(n)$. By `localHeight_restrict`,
$H(\tau(m))(\chi)=H(m)(\tau^*\chi)=H(m)(\chi)$. The identity
$\delta m=\tau(m)\delta$ and commutation of the actions give the right
translation law. Thus the coordinate $h_\delta$ satisfies
$$
h_\delta(mx)=H(m)+h_\delta(x)=h_\delta(xm).
$$
The two shifts for $m^{-1}xm$ cancel. For a new origin $\delta'$, write
$x=m\delta'$. The left translation law gives
$$
h_{\delta'}(x)=H(m)=h_\delta(x)-h_\delta(\delta').
$$
This step uses no compatibility assumption on $\delta'$.

## Fibres and quotient

For the quotient, `affineHeight_orbits` shows that $x$ and $y$ have equal
coordinates exactly when $y=mx$ for $m$ in the kernel. In one direction
this uses the zero shift. In the converse direction take the unique $m$
provided by the left chart at $x$ and cancel the shared summand. The
coordinate thus descends to an injection. Each element of the height image
has a representative $H(m)$ and hence comes from the class of $m\delta$.
`Equiv.ofBijective` assembles the equivalence of the quotient with this
image, with the required value on every representative.

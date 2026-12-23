# Vanishing of the affine height on rational support

`Langlands.Stabilization.Descent.SupportHeightStatement` gives the product
formula step in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.5.3 (1), p. 695. This is the step in the branch where
the invariant coefficient is nonzero. It starts with the rational point
and the local conjugacy conditions. Existence of such a point from the
coefficient, and the branch using a proper endoscopic datum, are separate
questions.

## Coordinates

Fix a rational origin $\delta$ of the twisted space. Write its points as
$x\delta$ and let $\theta$ be the automorphism induced by $\delta$.
Outside a finite set $V$ write the distinguished compact spaces as
$K_v\xi_v\delta$. The assumption $\xi_v\in K_v$ almost everywhere means
precisely that $\delta$ belongs to these spaces almost everywhere, as
in VI.1.1, p. 592. Only compactness of the subgroups and this eventual
membership are needed. Values of $K_v$ and $\xi_v$ on $V$ play no role in
the calculation.

For a $\theta$-invariant rational character $\chi$ of $G$,
`SupportHeight.localLog` evaluates the adelic character logarithm on the
adele supported at a single place, giving $\ell_v(x)=\log|\chi(x)|_v$.
The affine height formula of VI.1.1, p. 593, subtracts the heights of
$\delta$ outside $V$, with the compact spaces as local origins there.
In the $\chi$ coordinate the height of $\delta$ relative to
$\xi_v\delta$ is $-\ell_v(\xi_v)$. Thus `SupportHeight.height` is

$$
\sum_{v\in V}\ell_v(x_v)+\sum_{v\notin V}\ell_v(\xi_v).
$$

Lean takes one `finsum` of the function `SupportHeight.completed` defined
by this choice at each place. The assertion includes finite support of
that function for **every** family $x_v$, so the convention for an
infinitely supported `finsum` is immaterial.

## Rational points

Let $\gamma\in G(F)$ and take $x_v=\gamma_v$ at every place.
`SupportHeight.Meets` expresses that for some $g_v\in G(F_v)$,

$$
g_v x_v \theta(g_v)^{-1}\in K_v\xi_v.
$$

If this holds at every $v\notin V$, the stated height is zero. This
formulation treats one invariant character at a time. It works for any
affine group scheme over the number field with an automorphism and
requires neither semisimplicity of the point nor a choice of stable class.

# The first transfer factor at a Kostant lift on the simply connected cover

`Langlands.Endoscopy.Tempered.KostantDeltaIStatement` isolates the
$\Delta_I$ calculation of Kottwitz, *Transfer factors for Lie algebras*,
§§5.5–5.9, pp. 136–137, especially the proof of Theorem 5.1. This is the
factor affected by a change of splitting in AGIKMS, Appendix D, Lemma
D.3.1, pp. 185–188.

Let $G$ be connected reductive over a nonarchimedean local field $F$,
and $K$ a separable closure. Choose a maximal torus $T$ and the covering
data of `AlgebraicFundamentalGroup.Choice`, including the torus $T_{\rm sc}$
in the simply connected cover of the derived group. The cover is affine
and locally of finite type. Fix splitting data $d$ on the cover, with
split pinning $q$. For a pinning $p$ obtained by scaling the simple root
vectors of $q$ by the integral principal coefficients, assume good
characteristic. Take a regular Cartan point $z$ for $p$ and a chart as in
`KostantSplittingInvariantStatement`, with group map inverse to affine
base change. Assume a fixed endpoint in the Kostant slice with the same
characteristic and a transporter $h$ from the Cartan vector. Its
conjugation identifies the pinned torus with $T_{\rm sc,K}$ via $e$.

Write $\pi:T_{\rm sc,K}\to T_K$ for the covering map on tori. Suppose
`IsDeltaIValue` holds for $d$, the coefficients $A$, the dual character
$s_T$ and the value $v$. In particular the splitting is rational and $A$
satisfies the $a$-data conditions. Suppose also that for every root
$\alpha$ of $T_K$ in $G_K$,
$$
 A_\alpha = d(\alpha\circ\pi\circ e)(z.\xi).
$$
Here the right side is the infinitesimal coefficient obtained by evaluating
that character on the dual number point. Then $v=1$. This assertion is
conditional on the lift and chart, and evaluates only the first factor.

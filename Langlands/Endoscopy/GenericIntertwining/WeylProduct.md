# Multiplication of two convergent Weyl integrals

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.7, compares the representatives
of two successive Weyl elements with the chosen representative of their
product. Section 2.3 uses multiplication of the intertwining integrals
and local coefficients in a reduced decomposition. Here is a two-step
calculation with the choice of lift and the measure comparison explicit.

Let $a,b,w$ be lifts between the Levi subgroups of $D,E,F$, in order
$D\to E$, $E\to F$, $D\to F$. Write the same letters for the group
elements. `LiftProduct` specifies $w=ba z$ with $z\in Z(M_D)$, including
centrality in the full Levi. Conjugation then gives the same action
$w\pi=b(a\pi)$ on the original carrier. For normalized sections the
extra left factor $z^{-1}$ acts by
$$
T=\delta_D^{1/2}(z^{-1})\pi(z^{-1}).
$$
Centrality makes $T$ a Levi intertwiner. Its inverse comes from $z$.
`align` uses this equivalence to go from the iterated target action to
the direct one.

Write $X,Y,Z$ for the left quotients in the integral of §1.7 for $a,b,w$
respectively. `WeylProductCoordinates` gives sections $u,v$ of the first
two quotient maps for which $b u(x)b^{-1}v(y)\in N_F$. Assume that
$$
(x,y)\longmapsto [b u(x)b^{-1}v(y)]\in Z
$$
is measure preserving for the product of the two specified s-finite
measures and the specified measure on $Z$. `Lift.Realizes` requires
descent and convergence with the given value on every section at every
group element, tested against the smooth dual of the inducing action.

`LiftProduct.eq_comp` assumes all three integral formulas, smoothness of
$\pi$ and closedness of $M_D$. Pulling the single integral back along
the chart gives joint absolute convergence on each scalar test. The
integrand becomes $T f(a^{-1}u(x)b^{-1}v(y)g)$. First integrate in $x$
using the formula for $J_a$. The outer formula for $J_b$ uses the smooth
dual of $a\pi$, which gives the same tests via the Levi equivalence.
Naturality under $T$, scalar Fubini and uniqueness of the representing
vector give
$$
J_w=I_F(T)\circ J_b\circ J_a .
$$
`map_align_eval` removes $T$ from the section values when $z=1$.
`coefficient_comp` applies the two functional equations successively,
with the final Whittaker functional pulled back by $I_F(T)$ for the
second equation. This yields the pointwise coefficient $C_a C_b$.

The reduced decomposition, centrality for specific lifts, the chart and
its measure normalization, and a common region of convergence or
continuation are separate inputs to an application to §2.3.

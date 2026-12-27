# Orbital integrals on the untwisting fibre

`InnerOrbitStatement` gives the rational consequences (1)–(3) of
Mœglin–Waldspurger, volume I, III.2.3 and the restriction of orbital
integrals at the start of III.2.4, p. 326. The field $F$ is a finite
extension of $\mathbf Q_p$ with its canonical topology. We take
the algebraic data of `InnerUntwistingStatement` in the same chart
of a rational point, using the hypotheses needed for the comparison.
In particular the centre in the generation hypothesis is $Z(H)(F)$
and the map $j$ identifies the chart with the scheme fibre above $d$.

`InnerOrbitComparison` records the conclusions on points. The
restriction $f\mapsto f\circ j$ along the closed embedding preserves
compact support and local constancy. For $x$ in the chart put
$\gamma=j(x)$. Every $h\in H(F)$ has the form
$$
h=\gamma^n z\,i(g),\qquad n\in\mathbf Z,\quad z\in Z(H)(F),
\quad g\in G(F).
$$
The centralizer of $\gamma$ consists of these products with $g$
in the twisted centralizer of $x$. Conjugacy in the fibre under $H(F)$
is equivalent to twisted conjugacy under $G(F)$.

Write $B$ for `TwistedSpace.ofAut` of the adjoint action of $a$ on
$G(F)$ and $C$ for the ordinary twisted space with identity
automorphism on $H(F)$. The natural map of left coset spaces
$$
e:Z_G(x;F)\backslash G(F)\longrightarrow Z_H(\gamma;F)\backslash H(F)
$$
is a measurable equivalence for the Borel structures. For every
Borel measure $\nu$ on the first quotient the equality is
$$
O_x^B(f\circ j,\nu)=O_\gamma^C(f,e_*\nu).
$$
Both sides use `TwistedSpace.orbitalIntegral`, with conjugation by
$g^{-1}$ on the left. There is no discriminant factor in this formula.
The assertion is a change of variables for the total Bochner integral
for complex functions. It gives no separate convergence or Haar
normalization assertion.

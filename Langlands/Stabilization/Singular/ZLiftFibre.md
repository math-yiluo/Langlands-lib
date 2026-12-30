# Rational lifts in a fixed stable class

The proof of Proposition 8.2 in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), p. 391, uses lifts through a z-extension. The rational and stable sums in §§9.1–9.2, pp. 391–392, have different component denominators. The following calculation relates those denominators on a fibre. It is an algebraic comparison for a z-extension, separate from the stabilization identity of Theorem 9.6.

Let $F$ be a characteristic-zero field and $Z\xrightarrow{i}H\xrightarrow{p}G$ a z-extension of connected reductive groups. Thus $Z$ is an induced central torus, the quotient is fppf and $H_{\rm der}$ is simply connected. `ZLiftFibreStatement` asserts surjectivity on rational points and equivalence of semisimplicity of a point and its image. For semisimple $x\in H(F)$ the full centralizer is connected reductive, so geometric conjugacy to $x$ over $\bar F$ is the stable condition upstairs.

For semisimple $y\in G(F)$, write $I=G_y^\circ$ and
$$
 A=G_y(F)/I(F),\qquad B=(G_y/I)(F),\qquad D=\operatorname{im}(A\to B).
$$
`ZLiftFibre p x y` is the set $L$ of $H(F)$-conjugacy classes geometrically conjugate to $x$ whose images are $G(F)$-conjugate to $y$. It is finite, and nonemptiness is equivalent to stable conjugacy of $p(x)$ and $y$, using the neutral centralizer in the Galois discrepancy condition. Then some $a$ in the geometric class of $x$ maps exactly to $y$.

For each such $a$, the statement gives an isomorphism $e$ of $B$ with the subgroup of $Z(F)$ preserving the geometric class of $a$ by translation. The map $dD\mapsto [i(e(d))a]$ is a bijection $B/D\simeq L$. In particular
$$
 |L|\,|A|=|B|,\qquad \sum_{c\in L}|B|^{-1}v=|A|^{-1}v\quad(v\in\mathbb C).
$$
The calculation uses the rational and stable component comparisons in `Geometric.Descent`. The second identity concerns a common value $v$. Comparison of orbital integrals with specified measures and central characters is a separate step.

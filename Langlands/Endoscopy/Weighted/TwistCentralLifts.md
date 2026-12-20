# Central representatives modulo the connected twisted centralizer

Let $G$ be connected reductive over a field $F$ of characteristic
zero. Let $\alpha$ be an automorphism with $\alpha^m=1$, for $m>0$
prime to a prime $p$. Use geometric points over $F^{\rm sep}$ and
write $N$ for the image of the neutral fixed group of $\alpha$.
For the induced automorphism $\tau$ on geometric points, `twistCenter`
is the subgroup $Z(G(F^{\rm sep}))^\tau$. The subgroup `twistIsotropy`
is its join with $N$, equivalently the product
$$
  I=Z(G(F^{\rm sep}))^\tau N.
$$
It is the subgroup $I_\eta$ of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 152, when $G=M$ and $\alpha$ is
conjugation by $\eta$.

`TwistCentralLiftsStatement` says that $I/N$ is finite and each of its
cosets has a representative in `twistCenter` killed by some positive
integer prime to $p$. This is the geometric part of the integral
representative argument in *L’endoscopie tordue n’est pas si tordue*,
manuscript §5.6, p. 65, and §5.7 (3), p. 67, used for the multiplicity
in §5.4 of the weighted lemma.

The formulation only needs to remove the $p$-part **modulo $N$**.
Indeed, the fixed center over the algebraic closure is a closed
subgroup of a torus. Its identity component is a torus contained in
$N$. Finiteness of its component group and divisibility of the neutral
torus on geometric points allow a torsion lift. For a fixed central
element $z$, take an $\alpha$-stable torus containing it. The norm
$t\mapsto\prod_{j=0}^{m-1}\alpha^j(t)$ has connected image in the
fixed group, so $z^m\in N$. Thus the $p$-primary part of a torsion
lift lies in $N$. This argument explains why the statement does not
require a separate bound on the order of the components of the center.
Integrality of the prime-to-$p$ representatives is a separate question.

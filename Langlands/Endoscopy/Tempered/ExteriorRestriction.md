# Irreducible restriction and the two signs

`exteriorRestriction` proves `ExteriorRestrictionStatement`, the
exterior case of the connected restriction discussed in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Remark 1.6.2 and Remark D.2.2. The proof
below is the one implemented in Lean.

## The two cosets

Write $G$ for the full group and $H$ for its open identity subgroup
`residualGroup B x`. The hypothesis $\varepsilon\ne1$ excludes the
first alternative of `ResidualComponent` and, in the second, the branch
with $s$ in the plus subgroup. What remains is the even orthogonal
case with $s$ outside the plus subgroup and $\varepsilon=e$, where
$e\notin H$, $e^2=1$, and the determinant character $\delta$ is $1$ on
$H$ and $-1$ off $H$. For $z\notin H$ this gives $\delta(ze)=1$, so
$ze\in H$. Hence $H$ has index two and is normal.

For a map between restricted models that commutes also with the action
of $e$, `ExteriorRestriction.extend` writes $z=(ze)e$ when $ze\in H$ and
obtains equivariance under all of $G$.

## Intertwiners of the restrictions

The labels are injective on occurrences by multiplicity freeness, so
`residualNaturality` applies. It says that each $H$-intertwiner $f$
from $\pi_b|_H$ to $\pi_a|_H$ satisfies
$f\circ(\langle s,b\rangle\,\pi_b(e))=(\langle s,a\rangle\,\pi_a(e))\circ f$.
By `B.Paired x` the signs $\langle s,a\rangle$ are $\pm1$. When the two
signs agree, cancelling the nonzero scalar shows that $f$ commutes
with $e$, and the preceding paragraph makes $f$ a $G$-intertwiner
(`ExteriorRestriction.commutes`). In particular every $H$-endomorphism
of one restricted model commutes with $G$.

## Irreducibility

`residualSplitting` gives admissibility of $\pi_b|_H$ and a finite
splitting into irreducible summands. There is a summand, since the
irreducible representation $\pi_b$ has a nonzero vector and every
vector is the sum of its components in the summands. The composite of the projection to a summand with its
inclusion is a nonzero $H$-endomorphism, hence a $G$-endomorphism.
Irreducibility of $\pi_b$ makes it surjective. The inclusion of this
summand is therefore an equivalence from an irreducible representation
onto $\pi_b|_H$, which is thus irreducible
(`ExteriorRestriction.irreducible`).

## The fibre of restriction

Take $c$ to be the image of $b$ under the determinant permutation of
the packet. Since $s$ lies outside the plus subgroup, the kernel of the
determinant on the component group, its determinant is $1$ in
$\mathbf Z/2$. The parity rule of the determinant action then gives
$\langle s,c\rangle=-\langle s,b\rangle$
(`ExteriorRestriction.opposite`), so $c\ne b$.

`ResidualCount.actualTwist` gives an equivalence from the determinant
twist of $\pi_b$ to $\pi_c$. The determinant character is trivial on
$H$, so `Clifford.twist_comp_subtype` turns it into an equivalence
$\pi_b|_H\simeq\pi_c|_H$.

Conversely let $\pi_a|_H\simeq\pi_b|_H$. Since the signs are $\pm1$,
$\langle s,a\rangle$ equals $\langle s,b\rangle$ or
$-\langle s,b\rangle=\langle s,c\rangle$. In the first case the
equivalence with $\pi_b|_H$, and in the second its composite with
$\pi_b|_H\simeq\pi_c|_H$, joins two occurrences of equal sign. By the
previous section it is a $G$-equivalence, and `ResidualCount.distinct`
gives $a=b$ or $a=c$.

## The Whittaker bound

Let $N\le H$ and $\psi$ be a character of $N$. By hypothesis the
Whittaker space of the admissible irreducible representation
$\pi_b|_H$ for the transported datum on the copy of $N$ in $H$ is zero
or has dimension one. `ResidualCount.restrict` is a linear equivalence
between the Whittaker space of $\pi_b$ for $(N,\psi)$ and that space.
It therefore preserves both alternatives in `Outer.AtMostOne`: a
subsingleton space and finite rank one.

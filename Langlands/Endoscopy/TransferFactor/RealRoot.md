# Real elliptic root factors for an ordinary pair

`Langlands.Endoscopy.TransferFactor.RealRootComparisonStatement` compares the
ordinary root factors of Langlands–Shelstad with `Real.EllipticDiscriminant`.
It uses the connected calculation in Kaletha–Mezo, Lemma 6.10.2, on both
sides. The hypothesis on conjugation excludes real and complex roots. There
is no twisting automorphism or disconnected discriminant in this statement.

Take maximal tori $T_H\subset H$, $T\subset G$ in connected reductive real
groups, split over $\mathbb C$, and a real isomorphism $f:T_H\to T$ carrying
the roots of $H$ into those of $G$ by transport along $f^{-1}$. Write $R$
for the roots of $G$ and $R_H$ for the transported roots. Evaluate on a real
point $f(\gamma_H)$ at which no root in $R$ has value one. In addition to
the ordinary $a$- and $\chi$-data conditions, `RealRoot.IsEllipticChoice`
requires $\bar\alpha=-\alpha$, $a_\alpha=\pm i$, and
$\chi_\alpha(w)=(w/|w|)^{-1}$ for $a_\alpha=i$ and $w\ne0$. The selected
half `positive` consists of the roots with $a_\alpha=i$. Its definition
needs no choice of a Borel.

Let $z_G,z_H$ be the lists of values indexed by the selected halves of $R,R_H$.
Write $D(z)=\prod_j(1-z_j)$, $P(z)=D(z)\overline{D(z)}$, and use the
supplied real factors
$$
 B(z)=\prod_j\operatorname{sgn}_{\mathbb C}((z_j-1)/i)^{-1},\qquad
 C(p)=\sqrt{|p|}.
$$
`RealRoot.Agrees` asserts that `deltaIIOf` equals $B(z_G)/B(z_H)\ne0$
and `deltaIVOf`, with the ordinary absolute value on $\mathbb R$, is positive
and has complex image $C(P(z_G))/C(P(z_H))$. For natural numbers satisfying
$2q_X=d_X+\#z_X$ for $X=G,H$, it also asserts
$$
 \frac{i^{d_H}}{i^{d_G}}\frac{\Delta_{II}}{\Delta_{IV}}
 =\frac{(-1)^{q_G}}{(-1)^{q_H}}\frac{D(z_H)}{D(z_G)}.
$$
The dimension identities are hypotheses on numbers. The formula isolates
the phase and does not compute the local epsilon factor.

## Sources and scope

* Langlands–Shelstad, *On the definition of transfer factors* (1987),
  §§2.5, 3.3 and 3.6, for the orbit product and Weyl discriminants.
* Kaletha–Mezo, arXiv:2605.06922v1, §6.10, Lemma 6.10.2, pp. 75–77,
  especially the connected calculation on p. 75 and the sign simplification.
  The two connected sides here give a specialization of those calculations
  to ordinary transfer. Pairing opposite roots gives $P(z)$, and the sign
  identity follows by combining the two ratios with $i^2=-1$.

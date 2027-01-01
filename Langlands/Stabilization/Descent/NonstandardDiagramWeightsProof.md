# Proof of the restrictions on the directed edge weights

`nonstandardDiagramWeights` proves
[NonstandardDiagramWeightsStatement](NonstandardDiagramWeights.md).
The directed weights give a way to deduce the possible increases in
scale from the two lattice equations of a [triple](../../Endoscopy/Nonstandard/Triple.md)
without using the classification of elementary triples.

## The two indices in the pairing

Write $C_D(i,j)=\langle\alpha_{D,i},\check\alpha_{D,j}\rangle$.
For arbitrary signed roots $i,j$ of the second group $B$, apply
transposition to $\alpha_{B,i}$ and $\check\alpha_{A,\tau j}$.
By the root and coroot equations and
[`DiagramIsogeny.pairing_ratMap`](../../Endoscopy/Weighted/DiagramIsogenyProof.md),
`Bound.pairing` gives

$$
b_i C_A(\tau i,\tau j)
=\langle j^*\alpha_{B,i},\check\alpha_{A,\tau j}\rangle
=\langle\alpha_{B,i},j_*\check\alpha_{A,\tau j}\rangle
=b_j C_B(i,j).
$$

Here $j^*$ and $j_*$ denote the lattice maps of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.6.1,
pp. 375–376, and vol. 2, VI.5.6, p. 697, (2)–(3).

## The sum of positive roots of $B$

The sum of all positive roots belongs to the additive monoid generated
by the simple roots. Express it with natural coefficients $h_j$ and apply
[`WeylCharacter.pairing_sum_positiveRoots_eq_two`](../../LinearAlgebra/SimpleReflectionWords.md)
to each simple coroot. Separating the diagonal term in
$\sum_j h_j C_B(j,i)=2$ gives

$$
  \sum_{j\ne i} -C_B(j,i)h_j = 2h_i-2.
$$

Off-diagonal Cartan entries are nonpositive. The left side is therefore
nonnegative, so $h_i\ge 1$. Dividing by $h_i$ gives a row of nonnegative
weights with sum $2-2/h_i<2$, since the diagonal weight is zero.

## An increasing edge

Cartan entries in opposite directions vanish together (`Adjacent.symm`).
On an edge both are strictly negative. The factors $h_i/h_j$ and $h_j/h_i$
cancel in the product of opposite weights, leaving the product of two
positive integers. This product is at least one and strictly less than
four, since each weight is bounded by its row sum.

Write $a,b$ for the negatives of $C_B(i,j),C_B(j,i)$ and $c,d$ for the
matching entries with signs reversed on the first group. For scales
$x<y$ at $i,j$ respectively, one has $xc=ya$ and $yd=xb$, so $a<c$,
$0<d<b$ and $cd=ab$. In particular $b,c\ge 2$. The bound $ab=cd<4$
forces $a=d=1$ and hence $b=c\in\{2,3\}$. The ratio $y/x$ is therefore
$b$, exactly the product of the opposite weights.

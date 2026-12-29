# Proof of integral orders and orbit weights from parabolic lines

The module `RaoLinesProof` proves
[`RaoLinesStatement`](RaoLines.md). The theorem `raoLines_of` derives it
from [`OrdinaryPositivityStatement`](OrdinaryPositivity.md),
[`GradedWallsStatement`](GradedWalls.md) and
[`ChamberPathStatement`](RaoChambers.md). The theorem `raoLines` applies
this reduction to [`ordinaryPositivity`](OrdinaryPositivityProof.md),
[`gradedWalls`](GradedWallsProof.md) and the first component of
[`raoChambers`](RaoChambersProof.md). The proof follows the calculations in
Arthur, *The local
behaviour of weighted orbital integrals*, Duke Math. J. 56 (1988), §3,
(3.1)–(3.9) and Lemma 3.1, pp. 236–240, and of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. The line norm is determined by the corresponding weight
evaluated at the height, and the wall orders add up along a gallery.

Fix the data of the statement. Write $h$ for `ordinaryHeight D π` and
$a_l$ for the restriction of the root $α_l$ to $a$.

## Heights at the reference chamber

The second part of `OrdinaryPositivityStatement`, applied to the separating
lines, gives `IwasawaHeights Q.D.P Φ a P₀ h`. The statement supplies the
chart hypotheses. The compact subgroup of `Q.D.P` lies in `D.K`, each Levi
element `Q.D.P.i m = D.incl (φ m)` lies in the range of `D.incl`, and the
radical of `Q.D.P` lies in the projection kernel at $P_0$.

## Graded walls from the blocks

The private lemma `walls_of_blocks` turns `IwasawaBlocks` into
`GradedWalls Q Φ a P₀ h α c q ψ s`, with $s$ the norm exponent of the line
data. For an adjacent pair $U,V$ along $y$ with $U\setminus V\subseteq P_0$
it keeps the label, motion, graded block, polynomial vector, weight
$λ_0$ and representation $ρ$ with vector $v$ given by `IwasawaBlocks`, and
verifies the remaining clauses of `GradedWalls` as follows.

- The heights at $U$ vanish on the radical of the block motion. An element
  of this radical is an element $p$ of the parabolic at $U$ with trivial
  Levi projection, and the private lemma `ordinaryHeight_mul_compact` in
  [`OrdinaryPositivityProof`](OrdinaryPositivityProof.md) computes the height of $p\,k$, for $k$ in the compact
  subgroup, as the height of the Levi projection of $p$, here $0$.
- Every block element admits factorizations $p\,k$ in all chambers $T$
  containing $V\setminus U$ with one Levi projection $m$, so
  `ordinaryHeight_mul_compact` gives $h(x,V)=π(\log m)=h(x,T)$.
- The Levi character is $ξ=χ\circ φ$, where $χ$ is the rational character
  of the `IwasawaLine` of $v$ at $V$. The character $ξ$ is continuous because
  `rationalCharacterEval` and $φ$ are. Since `D.incl (φ m)` lies in the
  parabolic at $V$ with Levi projection $φ(m)$ (`D.retract`), the line
  property gives $ρ(Q.D.P.i\,m)v=ξ(m)v$.
- $v\neq0$, since $\|ρ(1)v\|=1$ by the normalization on the compact subgroup.
- An element of the radical of the block motion in the kernel of the graded
  block projection lies in the parabolic at $V$ with trivial Levi
  projection, so it fixes $v$.
- The norm identity $\exp(-λ_0(h(u,V))/s)=\|ρ(u^{-1})v\|$ is the first part
  of `OrdinaryPositivityStatement` for this line.

## Integral orders

For a chamber $T$ and a coordinate $i$ write $λ=λ_{Ti}$. The first part of
`OrdinaryPositivityStatement` gives
$$
 \exp(-λ(h(g,T))/s)=\|ρ_{Ti}(g^{-1})v_{Ti}\|
$$
for all $g\in G$. The sup norm of the finite nonempty family $ρ_{Ti}(g^{-1})v_{Ti}$
is the norm of one of its coordinates (private lemma `value_of_norm`), so the
left side is a field norm. With the dominance of $λ$ on the roots of $T$,
`GradedWallsStatement` gives `AdjacentHeights Q Φ a P₀ T h α c q ψ λ s`.

`ChamberPathStatement` provides a path of adjacent chambers from $P_0$ to
$T$ whose leaving roots lie in $P_0\setminus T$ and entering roots in
$T\setminus P_0$. The private lemma `path_order` inducts along this path.
At the first chamber $P_0$ the partial sum
$\sum_{q(l)=r,\ α_l\in P_0}c_l a_l$ is empty, since no $α_l$ lies in $P_0$.
At each step `AdjacentHeights` gives one label $r'$ for all entering listed
roots and a natural number $d$ equal to $λ$ of their weighted sum. No listed
root leaves, since leaving roots lie in $P_0$. The private lemma `add_wall`
writes the new partial sum for $r$ as the old one plus the weighted sum of
the entering roots if $r'=r$, and plus $0$ otherwise. Hence $λ$ of the
partial sum stays a natural number, and at the last chamber
$$
 k=λ_{Ti}\Bigl(\sum_{q(l)=r,\ α_l\in T}c_l a_l\Bigr)
$$
for some $k\in\mathbb N$, which is the first conclusion.

## Orbit weights

For an orbit chart $W$ of degree zero, `RaoWeights` asks for Levi and
extremal data. The Levi data take the root list $α$, the characters $χ$,
the coefficients $c$ and the permitted lists of the statement, with the zero
polynomial family. The extremal data are indexed by
$Λ=\mathrm{Fin}(\#\text{chambers})\times J_Z$, where $J_Z$ is the
coordinate type `Z.J` and $J$ is the separate label type. The index of
$(U,i)$ pairs the number of $U$ in an enumeration of the chambers with
$i$, using the number of $P_0$ if $U$ is not a chamber. This indexing
recovers every chamber and coordinate, so `Z.recover` gives the required
reconstruction identity. The extremal data use the
weights, dual vectors, norm exponent, representations composed with $j$,
vectors, labels, characters $ψ$ and multiplicities of the statement, and
the orders of the previous section. The unit norm of each vector is the
normalization on the compact subgroup at $g=1$.

For `RaoWeights`, the exclusion of $α_l$ from $P_0$ and algebraicity of
the orbit vectors hold by hypothesis. For $ω$ indexing $(T,i)$, raising
the line norm formula at $j(n)$ to the positive power $s$ gives
$$
 \|ρ_ω(j(n)^{-1})v_ω\|^s=\exp(-λ_ω(h(j(n),T))).
$$
The hypothesis on `P.v` gives the prescribed modified weight. The graded
walls were constructed above, and every $ω$ comes from a chamber and
coordinate whose weight is dominant on that chamber.

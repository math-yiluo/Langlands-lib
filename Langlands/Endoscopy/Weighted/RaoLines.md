# Integral orders and orbit weights from parabolic lines

`RaoLinesStatement` derives the height and weight part of
[RaoCover](RaoCover.md) from representations and parabolic factorizations.
It combines the extremal vector and adjacent chamber calculations of Arthur,
*The local behaviour of weighted orbital integrals*, §3, (3.1)–(3.9) and
Lemma 3.1, pp. 236–240, with the symmetric logarithms of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195. This derived statement is conditional on the group
data below. In particular, identifying the weighted root sum with the pole
of one vector on each wall is an input.

## Parabolic lines

Use a parabolic motion $Q$ and moving orbit $P$ over a nonarchimedean local
field $F$. The ambient and Levi groups $G,M$ are second countable locally
compact Hausdorff with their Borel measurable spaces. Take a root set $Φ$,
Levi space $a$, reference chamber $P_0$, Iwasawa family $D$ for $G$ and
linear projection $π$ from the real dual of the rational characters of the
algebraic Levi. Write $h$ for `ordinaryHeight D π`. Assume
[separating lines](OrdinaryPositivity.md). The compact subgroup of $Q$ lies
in the compact of $D$, the Levi embedding factors through the rational Levi
by a continuous homomorphism, and the radical lies in the projection kernel
at $P_0$.

For a radical orbit $R$ and homomorphism $j:R.G(F)\to G$, `RaoLineData`
supplies a finite family of lines in each chamber $T$. The weights
$λ_{Ti}$ are nonnegative on the restricted roots of $T$ and recover a
vector $x\in a$ by $x=\sum_i λ_{Ti}(x)d_{Ti}$ for specified vectors
$d_{Ti}$. Each normalized generator $v_{Ti}$ satisfies `IwasawaLine` for
its representation $ρ_{Ti}$ and weight. Its orbit vector pulled back by $j$
is algebraic in the sense of [RaoInverse](RaoInverse.md). The common
exponent $s>0$ converts the norm on $F$ to the residue normalized absolute
value by raising it to the power $s$.

## Root list and blocks

Take roots $α_l\in Φ$ outside $P_0$, coefficients $c_l$, labels $q(l)$ and
characters $χ_l,ψ_r$. Require the permitted lists of `OrbitChart.LeviData`,
$χ_l=ψ_{q(l)}^{m_l}$ on the torus with $m_l>0$, and $ψ_r\ne1$ on general
positions. Near one in general position, $P.v$ on $G$ is the twisted weight
of the heights $h$ modified by this root list and the parameters for $χ,c$.

For adjacent $U,V$ along $y$ with $U\setminus V\subseteq P_0$,
`IwasawaBlocks` assumes the motion, common entering label, graded block,
scalar action and polynomial vector data of [GradedWalls](GradedWalls.md).
Write $a_l$ for the restriction of $α_l$ to $a$. For the polynomial vector
$f$ of the chosen line of weight $λ_0$ at $V$, require $λ_0(y)<0$ and
$$
 \sum_{α_l\in V\setminus U} c_l a_l
 = \frac{\operatorname{poleOrder}(f)}{λ_0(y)}y.
$$
The earlier radical lies in the projection kernel at $U$, and the kernel of
the graded block projection lies in the projection kernel at $V$. The
block elements lie in the reference radical. Each admits factorizations
in all chambers containing $V\setminus U$ with the same Levi projection.
The Levi acts continuously on each vector of the representation of the
chosen line.

## Conclusions

For every $T,i,r$ there is a natural number $k$ with
$$
 k=λ_{Ti}\left(\sum_{q(l)=r,\ α_l\in T} c_l a_l\right).
$$
The statement also gives `IwasawaHeights` at $P_0$ and `RaoWeights` for
$h$. To see the reduction, evaluate the parabolic lines using
`OrdinaryPositivityStatement`. The common Levi projections yield equal
heights. The kernel at $V$ fixes its line generator and the algebraic
character of this line pulls back to a continuous eigencharacter on $M$.
Thus the hypotheses of `GradedWallsStatement` hold. Each target line norm
is a field norm since a finite nonempty family of coordinates attains its
maximum. The resulting adjacent orders are natural numbers. Along a
[separating path](RaoChambers.md) from $P_0$ to $T$, no listed root leaves,
and all roots entering at a step have the same label. The partial sum for
$r$ starts at zero and increases at each step by the corresponding order
if the label is $r$, and by zero otherwise. This gives the displayed
formula. Indexing the extremal vectors by chambers and coordinates now
provides the orders required by [ExtremalHeights](ExtremalHeights.md).

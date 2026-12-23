# From oriented rank-one blocks to adjacent height ratios

`GradedWallsStatement` implements the reduction from a single extremal
vector on each wall to the adjacent ratios of [RaoHeights](RaoHeights.md).
The order convention comes from Arthur, *The local behaviour of weighted
orbital integrals*, §3, (3.2)–(3.4), pp. 237–238, and the adjacent
calculation in Lemma 3.1, pp. 239–240. It is used for the symmetric
logarithms in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–195. The formulation is a derived
implication conditional on the following geometry.

## Oriented walls

Let $Q$ be a parabolic motion over general positions in a split torus over
a nonarchimedean local field $F$. Take a finite root list $α_i$ with real
coefficients $c_i$, labels $q(i)$ and characters $ψ_r$. Write $a_i$ for
the restricted root vector of $α_i$. Fix the reference chamber $P$, a
positive scale $s$ and Iwasawa heights $h$ as in `IwasawaHeights`.

`GradedWalls` requires data for every adjacent pair $U,V$ along $y$ with
$U\setminus V\subseteq P$. Here $y$ is simple for $U$ and $-y$ for $V$.

* The listed entering roots have a single label $r$. A motion $N$ for
  $U$ has the same Levi embedding, compact subgroup, ambient quotient
  measure and moving ambient points as $Q$. The earlier height vanishes
  on its radical $R$, the Levi normalizes $R$, and $N$ satisfies the local
  finiteness condition on its Levi orbit.
* There is a [graded block](GradedBlock.md) in $R$. Eventually the inverse
  adjoint action at the moving Levi point acts on this block as specified
  by `Action` with scalar $ψ_r(b)$. Block elements $E(x)$ lie in the
  reference radical. Their heights for $V$ agree with those for every
  chamber containing $V\setminus U$.
* A representation $ρ$ of the ambient group has a nonzero Levi eigenvector
  $v$ of continuous character, and its Levi orbit maps are continuous.
  The projection kernel fixes $v$. A polynomial vector $f$ gives
  $ρ(E(x)^{-1})v$. A functional $λ_0$ satisfies $λ_0(y)<0$ and
  $\|ρ(u^{-1})v\|=\exp(-λ_0(h_V(u))/s)$ for $u\in R$.
* The normalization for this **one** vector, with $k$ its
  [pole order](GradedOrder.md), is

$$
 \sum_{α_i\in V\setminus U} c_i a_i=\frac{k}{λ_0(y)}y.
$$

The sum allows several roots on the same line. The identity specifies
their combined coefficient. Identifying this sum with the coefficient
for particular twisted group data remains a geometric input.

## Change of weight

Assume the two groups are second countable locally compact Hausdorff and
each $ψ_r$ avoids one on general positions. Take any chamber $T$ and
functional $λ$ nonnegative on its restricted positive roots. Assume
$\exp(-λ(h_T(u))/s)$ is a field norm for each $u$ in the reference
radical. Then `AdjacentHeights` holds for this target chamber and weight.

Indeed consider a pair as above with leaving roots in $P\setminus T$ and
entering roots in $T\setminus P$. The root $-y$ is the restriction of an
entering root, giving $λ(y)\le0$. Set $r'=λ(y)/λ_0(y)\ge0$. Orthogonality
of the heights and $h_U(u)=0$ give $h_V(u)\in\mathbb R y$ for $u\in R$.
Thus $\exp(-λ(h_V(u))/s)=\|ρ(u^{-1})v\|^{r'}$. On $E(x)$ this is a
field norm by height agreement. `GradedOrderStatement` therefore gives
a natural number $d=kr'$, the required pairing with the displayed sum.
The projected coordinate and commutator come from `GradedBlockStatement`.
[WallRepresentative](WallRepresentative.md) and
[TransportPole](TransportPole.md) give the ratio on the full Levi orbit,
using this $d$ and exponent $r'$. This statement requires no assertion
about a limit in positive characteristic.

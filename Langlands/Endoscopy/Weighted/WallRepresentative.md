# Conjugation and change of representative for a rank-one radical

`WallRepresentativeStatement` gives the change of frame in
[TransportPole](TransportPole.md) for the rank-one extremal vectors of
Arthur, *The local behaviour of weighted orbital integrals*, §3, (3.2)–(3.4),
pp. 237–238, and Lemma 3.1, pp. 239–240. It treats the measure on the
Levi orbit used with the modified weights of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. The Borel section and transport assertions are derived here
for the topological groups in the parabolic integral.

## Representatives

`QuotientBorelSectionStatement` gives a measurable section of the left
coset map $M\to A\backslash M$ for a closed subgroup $A$ of a second
countable locally compact Hausdorff group $M$ with its Borel structure.
One way to obtain this is to use a complete compatible metric and a
countable dense sequence in $M$. For each coset, choose the first sequence
point whose open ball of radius one meets the coset. At step $j+1$ choose
the first point whose ball of radius $2^{-j-1}$ meets the coset and whose
distance from the preceding point is less than $2^{-j}+2^{-j-1}$. Such a
point exists by density. The quotient map is open, so the tests are Borel.
The resulting Cauchy sequence has a measurable limit in the closed coset.

## Conjugating the radical

In `ConjugateWallStatement` the ambient group $G$ also satisfies these
topological hypotheses. Let $i$ denote the Levi embedding in the chart of
the parabolic motion $N$, with $i(M)$ normalizing the radical $U$. The
field is second countable, nontrivially normed and Borel. The given map
$π:U\to F^n$ sends radical Haar measure to a measure absolutely continuous
with respect to a product of a sigma-finite measure without point masses.
At the base point $p(b)$ the commutator change $c_{p(b)}$ satisfies
$π(c_{p(b)}(u))=Δ_{χ(b)-1}(π(u))$ for all $u$ eventually in $b$.

Let $ρ$ be a representation of $G$ on a finite coordinate space, continuous
on Levi orbits of vectors. Assume $ρ(i(m))v=ξ(m)v$ for a continuous
character $ξ$ and

$$
 f(π(u))=ρ(u^{-1})v,\qquad h(u)=\|f(π(u))\|^s.
$$

Then `ParabolicMotion.WallCoordinates` holds. In fact, for the chosen
representative $m$ of $x$ put $a=i(m)$ and take

$$
 z_x(u)=π(aua^{-1}),\qquad τ_x(w)=ξ(m)ρ(a^{-1})w.
$$

The conjugation is a continuous automorphism of $U$ and hence preserves
the Haar measure class. The maps have the required measurability by the
section and the continuity assumptions. In the left quotient convention
the moving point at $x$ is conjugated by $m^{-1}$ on the left and $m$ on
the right. Conjugating the resulting commutator by $a$ therefore gives
the base commutator applied to $aua^{-1}$. The eigenvector identity gives
$τ_x f(z_x(u))=f(π(u))$, as required. This reduction leaves the construction
of the single coordinate $π$ and the base commutator computation explicit.

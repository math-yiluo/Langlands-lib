# From oriented rank-one blocks to adjacent height ratios: proof

The module `Langlands.Endoscopy.Weighted.GradedWallsProof` proves
`GradedWallsStatement` of [GradedWalls](GradedWalls.md) as the theorem
`Langlands.Endoscopy.Weighted.Unramified.gradedWalls`. The argument is the
change of weight sketched on that page, after Arthur, *The local behaviour
of weighted orbital integrals*, §3, (3.2)–(3.4) and Lemma 3.1, as used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195.

## Structure

* `exists_entering_root`: if $U$ is a chamber and $U,V$ are adjacent along
  $y$, then $-y$ is the restricted root of some $β\in V\setminus U$.
* `gradedWalls_of`: `GradedWallsStatement` follows from
  `RankOne.GradedBlockStatement` ([GradedBlock](GradedBlock.md)),
  `RankOne.GradedOrderStatement` ([GradedOrder](GradedOrder.md)),
  `WallRepresentativeStatement` ([WallRepresentative](WallRepresentative.md))
  and `TransportPoleStatement` ([TransportPole](TransportPole.md)).
* `gradedWalls` applies `gradedWalls_of` to the proofs
  `RankOne.gradedBlock` (module `GradedBlockProof`), `RankOne.gradedOrder`
  (module `GradedOrderProof`), `wallRepresentative` (module
  `WallRepresentativeProof`) and `transportPole` (module
  `TransportPoleProof`).

## The entering root

By adjacency $y$ is the restriction of some $γ\in U$ and $-y$ that of some
$β\in V$. The chamber $U$ is the set of roots positive at a point $x\in a$.
Pairing with $x\in a$ only sees the orthogonal projection to $a$
(`Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right`), so
$⟨β,x⟩=-⟨γ,x⟩<0$. Hence $β\notin U$.

## The reduction

Fix the data of `GradedWallsStatement`, a target chamber $T$ with weight
$λ$, and a pair $U,V$ adjacent along $y$ with $U\setminus V\subseteq
P\setminus T$ and $V\setminus U\subseteq T\setminus P$. The hypothesis
`GradedWalls` at this pair gives the label $r$, the motion $N$ with radical
$R$, the graded block $D$, the polynomial vector $f$, the functional $λ_0$
with $λ_0(y)<0$, the representation $ρ$, the eigenvector $v$ and the
character $ξ$.

1. **Sign of the target weight.** The root $β$ of `exists_entering_root`
   lies in $V\setminus U\subseteq T$, so $λ(-y)=λ(a_β)\ge0$. Put
   $r'=λ(y)/λ_0(y)$. Then $r'\ge0$.
2. **Heights on the radical.** For $u\in R$ the positivity field of
   `IwasawaHeights`, together with $h_U(u)=0$, gives $h_V(u)=t\,y$ for a
   real $t$. Hence
   $\exp(-λ(h_V(u))/s)=\exp(-λ_0(h_V(u))/s)^{r'}=\|ρ(u^{-1})v\|^{r'}$.
3. **Field-norm values.** For a block coordinate $x$, the vector $f(x)$
   equals $ρ(E(x)^{-1})v$. Height agreement for the chamber $T\supseteq
   V\setminus U$ turns $\|f(x)\|^{r'}$ into $\exp(-λ(h_T(E(x)))/s)$. Since
   $E(x)$ lies in the reference radical, this value is a field norm by
   hypothesis.
4. **Graded block.** `GradedBlockStatement` is applied to $D$, the Haar
   measure of $R$ and additive Haar measure on $F^n$. It gives
   quasi-measure-preservation of the projected logarithm and the projected
   commutator identity. Applied to the restriction of $ρ$ to $R$, with $v$
   fixed by the projection kernel, it gives that $f$ is nonzero at $0$ and
   that $f(π(u))=ρ(u^{-1})v$ for $u\in R$, where $π$ is the projected
   logarithm `D.logProj`.
5. **Order.** `GradedOrderStatement` for the law of $D$ and $f$ gives a
   pole (`RankOne.Pole`) at the canonical order $k$. With exponent $r'$ and
   the field-norm values of step 3 it gives a natural number $d$ with
   $d=k\,r'$.
6. **Coordinates.** The second component of `WallRepresentativeStatement`
   (`ConjugateWallStatement`) takes the character $b\mapsto ψ_r(b)$, the
   displacement of the law, the vector $x\mapsto f(x)$, the exponent $r'$,
   the height function $g\mapsto\exp(-λ(h_V(g))/s)$, the normality of $R$
   under the Levi and the data of steps 2 and 4. The eventual commutator
   identity combines the action hypothesis of `GradedWalls` with the
   projected commutator identity of step 4. The norm identity
   $\exp(-λ(h_V(u))/s)=\|f(π(u))\|^{r'}$ on $R$ is step 2 rewritten by the
   orbit identity. The result is `ParabolicMotion.WallCoordinates`.
7. **Transport.** `tendsto_eval_punctured` (module
   `ExtremalCoordinatesProof`) shows that $ψ_r(b)$ tends to $1$ through
   values $\ne1$, since $ψ_r$ avoids one on general positions.
   `TransportPoleStatement`, with the pole of step 5 and the coordinates of
   step 6, gives `ParabolicMotion.WallRatio` for exponent $d$.
8. **Exponent.** By the normalization of `GradedWalls`,
   $λ\bigl(\sum_{α_i\in V\setminus U}c_ia_i\bigr)=k\,λ(y)/λ_0(y)=k\,r'=d$.

The remaining fields of `AdjacentHeights` (labels, Levi embedding, compact
subgroup, measure, moving points, vanishing of the earlier height, local
finiteness) are those supplied by `GradedWalls`.

## Instances

The file uses the normed field structure `LocalGalois.localNormedField F`
and the Borel σ-algebra of $F$, as `GradedWalls` does. The Borel and
second countability instances for the metric topology, needed by
`ConjugateWallStatement` and `TransportPoleStatement`, hold by `rfl` and
`Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology`. The
radical is second countable as a subspace and locally compact as a closed
subgroup. $F$ is Hausdorff by `Langlands.BruhatTits.localField_t2Space`, and
its punctured neighbourhoods of $0$ are nontrivial by
`Langlands.HarmonicAnalysis.LinearHaarScaling.Internal.nhdsNE_neBot`.

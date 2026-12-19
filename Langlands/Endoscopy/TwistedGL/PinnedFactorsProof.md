# Pinned transport of the pair factors: proof

`pinnedFactors` proves `PinnedFactorsStatement`. The statement isolates the
scalar normalization in the left rectangle of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, Theorem 3.4.2, pp. 71–72. There the pair factors of the
inducing blocks are moved by the pinned twist, which reverses the blocks,
replaces each representation by its conjugate dual and changes the parameter
$s$ to $i\mapsto -s_{ri}$, where $r$ reverses the indices (§2.4, pp. 42–44).
The Lean proof has three parts.

## The epsilon monomial

Let $c$ be the continuous field involution with $\psi\circ c=\psi$, write
$C$ for entrywise application of $c$ to matrices, and $\theta\rho$ for pullback
of $\rho$ by the pinned twist of its rank. Let $\pi$, $\tau$ be irreducible,
admissible and tempered of positive ranks, and suppose $a=(c_0,k)$ is the
epsilon monomial $c_0q^{-ks}$ of $\pi\times\tau^\vee$ in the sense of
`IsBlockPairEpsilonFactor`, that is, the epsilon factor computed through
square-integrable Langlands data (`IsLanglandsPairEpsilonFactor`, the product
of the Jacquet–Piatetski-Shapiro–Shalika factors of all block pairs, Henniart
2002, 2.8). The proof writes both ranks as successors and moves to the
Rankin–Selberg integral relation `IsPadicSymmetricEpsilonFactor`, in which the
order of the pair is fixed by the ranks:

$$
(\pi,\tau^\vee)\longmapsto(\tau^\vee,\pi)\longmapsto(\tau^\vee\circ C,\pi\circ C)
\simeq(\theta\tau,(\theta\pi)^\vee).
$$

1. Irreducible tempered representations of positive rank are generic for every
   additive character (`Classification.temperedUnitarityAndGenericity`). This
   applies to $\pi$, to $\tau^\vee$ and, after the pinned pullback, to
   $\theta\tau$ and $(\theta\pi)^\vee$: pullback by a continuous group
   automorphism keeps irreducibility and temperedness, temperedness passes to
   the smooth dual, and admissibility with cofinality of compact open
   subgroups gives irreducibility of the dual.
2. For generic pairs, `genericLanglandsPairEpsilonFactorComparison` turns the
   epsilon factor through Langlands data into the integral relation for
   $(\pi,\tau^\vee)$ with the same monomial $a$.
3. `isPadicSymmetricEpsilonFactor_comm`, proved in this file, exchanges the two
   members. When the ranks differ, the symmetric relation already refers to the
   same ordered relation in both orders
   (`isPadicSymmetricEpsilonFactor_of_le`, `isPadicSymmetricEpsilonFactor_of_lt`).
   For equal ranks it is `isPadicPairEpsilonFactor_swap_equalRank`, which needs
   both representations of Whittaker type; genericity gives this through
   `isOfWhittakerType_of_isGeneric`.
4. `FieldTransport.isPadicSymmetricEpsilonFactor_comp_iff` transports the
   relation along $c$, viewed as an automorphism over $\mathbb Q_p$ by
   `PinnedPair.padicAut`. The character condition of that theorem is exactly
   the hypothesis $\psi\circ c=\psi$, and the measure condition is
   `PinnedPair.map_additiveHaar`: a continuous field involution preserves
   every additive Haar measure. So $a$ is the monomial of
   $(\tau^\vee\circ C,\pi\circ C)$ with the original $\psi$ and $\nu$.
5. `ECR.SymmetricBlocks.pinnedDualEquiv` identifies $\theta\tau$ with
   $\tau^\vee\circ C$, and `PinnedPair.dualPinnedEquiv` identifies $\pi\circ C$
   with $(\theta\pi)^\vee$; `IsPadicSymmetricEpsilonFactor.congr_equiv`
   transports the relation to $(\theta\tau,(\theta\pi)^\vee)$.
6. To return to Langlands data, `langlandsPairEpsilonFactorExistence` gives
   some epsilon monomial $e_0$ of $\theta\tau\times(\theta\pi)^\vee$ with data in
   the saturated universes, and `langlandsPairEpsilonUniverseComparison` moves
   it to the universes of the statement. Step 2 for this pair shows that $e_0$
   satisfies the integral relation, which determines the monomial
   (`IsPadicSymmetricEpsilonFactor.unique`). Hence $e_0=a$.

The modules `PinnedPairTransportProof` (in `Endoscopy/GenericIntertwining`)
and `FieldTransport.Padic` supply `PinnedPair.padicAut`,
`PinnedPair.map_additiveHaar`, `PinnedPair.dualPinnedEquiv` and the field
transport; the epsilon part does not use the change-of-character step of the
L-polynomial argument, because here $\psi$ is fixed by $c$.

## The inversions

`thetaWeyl σ` is $r\sigma r$. `mem_permutationInversions_thetaWeyl` shows that
$(i,j)$ is an inversion of $r\sigma r$ exactly when $(rj,ri)$ is an inversion of
$\sigma$: both say $i<j$ and $\sigma(ri)<\sigma(rj)$, because $r$ reverses the
order. For an inversion $(i,j)$ of $r\sigma r$, the block of `thetaBlocks` at
$i$ is $\theta\pi_{ri}$ and the dual block at $j$ is $(\theta\pi_{rj})^\vee$,
while the hypothesis at the inversion $(rj,ri)$ of $\sigma$ concerns
$\pi_{rj}\times\pi_{ri}^\vee$. So the transported table
`thetaPairs L`, `thetaPairs e` is correct at $(i,j)$: the polynomial by
`pinnedPairTransport` and the monomial by the first part, both applied to
$\pi_{rj}$ and $\pi_{ri}$, whose ranks are positive by `BlockShape.positive`.

## Numerator and denominator

`prod_permutationInversions_thetaWeyl` reindexes a product over the inversions
of $r\sigma r$ as a product over the inversions of $\sigma$ along the involution
$(i,j)\mapsto(rj,ri)$ (`Finset.prod_nbij'`). After reindexing, the factor at an
inversion $(i,j)$ of $\sigma$ involves only `L i j` and `e i j`, at the
differences $1+(-s_j)-(-s_i)=1+s_i-s_j$ in the numerator and
$(-s_j)-(-s_i)=s_i-s_j$ in the denominator, using $r(ri)=i$ and
`thetaParameter s k = -s (rk)`.
This is the factor of `normalizingNumerator` and `normalizingDenominator` for
$\sigma$, `L`, `e` and $s$, so the two products agree term by term at every
parameter.

# Connected reductivity of the full centralizer of a toral Lie element

`Langlands.Endoscopy.Weighted.toralLieCentralizer` proves
[`ToralLieCentralizerStatement`](ToralLieCentralizer.md). Let $i:T\to G$ be the
split maximal torus of the pinning over the separably closed field $k$. Write
$z=di(\xi)$ and let $j:H\to G$ be the given closed representative of the
scheme centralizer of $z$. The proof identifies this entire subgroup functor
with the centralizer of a cocharacter. It allows singular $z$, including zero.

## Choosing a cocharacter

`IsToralTangent` identifies the integer-linear functional
$Z(\chi)=x(\mathrm{toralLinear}(\chi))$ on the character lattice with
$d\chi(\xi)$, the infinitesimal coefficient of the character value.
Since the Weyl order is a unit in $k$, `toralLeviDirection` supplies a
cocharacter $\nu$ satisfying
\[
  \langle\alpha,\nu\rangle=0 \quad\Longleftrightarrow\quad d\alpha(\xi)=0
\]
for every root. The pairing on the left takes values in $\mathbb Z$. The
cocharacter also has the same pairing with $w\chi$ and $\chi$ whenever the
Weyl element $w$ preserves $Z$. Write $M=Z_G(i\circ\nu)$, represented by
`Dynamic.Affine.centralizerHom`. By `dynamicCentralizerReductive`, $M$ is
connected reductive.

In `exists_direction`, take $n\in N_G(T)(k)$ fixing $z$ and write $\sigma$
for its conjugation on $T$. By `GeometricLie.normalizingAut_inv_fixes`,
$\sigma^{-1}$ fixes the dual-number point $\xi$. The image assertion of
`GroupScheme.weylGroup` realizes $\chi\mapsto\chi\circ\sigma^{-1}$ as a
Weyl element. Evaluating at $\xi$ shows it preserves $Z$. Invariance of the
pairing under the simultaneous actions on characters and cocharacters,
together with its perfectness, gives $\sigma\circ\nu=\nu$. Thus $n\in M(k)$
by `normalizerPoint_mem_dynamicCentralizer_iff`.

## The tangent calculation

For a nonzero vector $Y$ in the $T$-weight space of $\chi$ in
$\operatorname{Lie}G$, `weight_criterion` gives
\[
  Y\in\operatorname{Lie}H \quad\Longleftrightarrow\quad d\chi(\xi)=0.
\]
Indeed `Lie.mem_elementCentralizerLie_iff_adjointDifferential_self` tests
whether the adjoint differential of $z$ kills the coordinates of $Y$.
`Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace` computes the
result as $d\chi(\xi)$ times those coordinates. The coordinate isomorphism
preserves nonvanishing.

`lie_le` deduces $\operatorname{Lie}M\subseteq\operatorname{Lie}H$.
The Lie algebra of $M$ is the weight-zero space for $i\circ\nu$ by
`Lie.mem_dynamicCentralizer_iff_mem_weightSpace_zero`. By
`weightSpace_cocharacter_eq_iSup` this is the sum of the $T$-weight spaces
with zero integral pairing against $\nu$. A nonzero character contributing
a nonzero space is a root, so the choice of $\nu$ applies. The trivial
character has zero differential directly.

## Containment of the full stabilizer

The tangent of a split torus is semisimple in the representation-theoretic
sense of `Lie.isSemisimpleElement_of_isSplitTorus`. This property passes to
$z$ by `Lie.IsSemisimpleElement.map`, so `Lie.semisimpleCentralizerSmooth`
makes $H$ smooth. The torus $T$ lies in $H$ by commutativity, hence in
$H^\circ$ by connectedness. It remains maximal split in both groups.

`connected_le` applies the weight criterion to $H^\circ$. Each of its roots
has a nonzero weight vector, which maps to a nonzero vector of the same
weight in $\operatorname{Lie}G$ because the inclusion is monic. This vector
belongs to $\operatorname{Lie}H$, so the corresponding root pairs to zero
with $\nu$. By `rootAnnihilatorCentrality`, $\nu$ is central in $H^\circ$.
This gives $H^\circ\subseteq M$ on all test schemes.

For $g\in H(k)$, the torus $gTg^{-1}$ also factors through $H^\circ$ and is
maximal split there. `move_to_normalizer` uses
`smoothMaximalSplitTorusConjugacy` in $H^\circ$ to find $q\in H^\circ(k)$
with $qg$ normalizing $T$. Since $qg$ fixes $z$, the normalizer calculation
gives $qg\in M(k)$. We already have $q\in M(k)$, hence $g\in M(k)$.
Smoothness makes $H$ reduced, and its rational points are dense over the
separably closed field. `SubgroupFunctor.range_le_of_dense_rationalPoints`
therefore upgrades this inclusion to $H\subseteq M$ as subgroup functors
in `stabilizer_le`.

## Equality

`eq_of_reverse_lie` factors $j$ through the closed immersion $M\to G$. The
induced $H\to M$ is closed. Its tangent map is surjective by the reverse
tangent inclusion above, using `SubgroupFunctor.lie_eq_range` and cancelling
the monomorphism $M\to G$. Now `lieSubgroupEquality` applies to the smooth
closed subgroup $H$ in the connected smooth affine group $M$. It gives full
range on every test scheme. Hence $j$ itself represents the cocharacter
centralizer, and `dynamicCentralizerReductive` yields `IsConnectedReductive H`.

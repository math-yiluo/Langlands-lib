# The rational parabolic action on the orbit filtration: proof

The theorem `Langlands.Endoscopy.Weighted.Unramified.raoParabolic` proves
[`RaoParabolicStatement`](RaoParabolic.md), the group action and modular
character facts behind Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195. The helper lemmas live in the
namespace `Langlands.Endoscopy.Weighted.Unramified.RaoParabolic`.

Throughout, $G$ is a smooth affine group over a field $k$ (a nonarchimedean
local field $F$ of characteristic zero in the main theorem), $\chi$ a
cocharacter, $P(\chi)$ the affine dynamic parabolic with its inclusion
`Dynamic.Affine.parabolicHom χ`, $Q$ its group of rational points and
$W_n$ = `RationalLie.weightsFrom χ n`, the sum of the adjoint weight spaces of
weights at least $n$.

## Tangent space

`iSup_natCast_weightSpace_eq_weightsFrom_zero` rewrites $W_0$ as the supremum
of the weight spaces of the natural weights. `mem_range_targetMapLinear_iff`
shows that for a subgroup functor represented by $j : H \to G$, a Lie algebra
element lies in the image of the differential of $j$ exactly when its dual
number point lies in the subgroup functor. With the dynamic Lie algebra
description `Langlands.GroupScheme.dynamicLie`, whose second clause says that
a Lie algebra element lies in $P(\chi)$ exactly when it lies in the sum of
the weight spaces of the natural weights,
`range_targetMapLinear_parabolicHom` gives
$\operatorname{im}(dj) = W_0$.

## Stability of the filtration

`pointCoordinates_eq_zero_of_mem_parabolic`: a coordinate function of negative
weight $w$ for the conjugation action of $\chi$ vanishes at every point of
$P(\chi)$. The proof writes the coordinate as a chart coordinate
(`DynamicLie.chartCoordinates_surjective`), identifies its value at the point
with the $w$-th Laurent coefficient of the conjugation orbit
(`Dynamic.CocharacterWeights.coeff_pointCoordinates_laurentOrbit`,
`pointRing_coeff_coaction`, with the torus $\mathbb{G}_m$ and the identity
cocharacter), and uses that this coefficient vanishes on $P(\chi)$
(`DynamicLie.chart_mem_parabolic_iff`).

`adjoint_mem_weightsFrom_of_mem_parabolic`: for a $k$-point $y$ of $P(\chi)$,
$\operatorname{Ad}(y)$ maps each $W_N$ into itself. For $Z$ of weight $d \ge N$
the coordinates of $\operatorname{Ad}(y)Z$ in the homogeneous basis of the
finite coordinate system `Lie.finiteCoordinates G` are read off with
`RationalLie.Orbit.eigen_coord` and `RationalLie.Orbit.eval_coord_base`; a
component of weight $m < N \le d$ is the value at $y$ of a coordinate of weight
$m - d < 0$, hence zero by the previous lemma, and
`RationalLie.Orbit.mem_of_coord` concludes.

`smul_mem_weightsFrom` transfers this to rational points: the affine point of a
rational point $r$ is the composite with `ringTestSelfIso`
(`sectionsCoeffEquiv_eq_comp`), so $r \in Q$ gives a point of the parabolic,
and the action $r \cdot a$ is $\operatorname{Ad}(r)a$ by definition.
`image_smul_weightsFrom` applies this to $q^{-1}$ and to $q$ and obtains
$\operatorname{Ad}(q^{-1})(W_n) = W_n$.

## Closedness

$Q$ is closed by `isClosed_rationalPoint_subgroup`, since $P(\chi)$ is
represented by the closed subgroup scheme `Dynamic.Affine.parabolicHom χ`
(`Dynamic.Affine.isRepresentedBy_parabolicHom`,
`Dynamic.Affine.isClosedSubgroup_parabolicHom`).

## Modulus

`affinePoints_modularCharacter_eq`: for a smooth affine group $P$ over $F$
and $g \in P(F)$, Mathlib's modular character satisfies
$\Delta(g) = |\det \operatorname{Ad}(g)|_F$, the residue normalized absolute
value. The ultrametric adjoint bound
`Langlands.Global.LocalModularCharacter.modularCharacter_le_of_adjoint_ultrametric`
gives $\Delta(h) \le \operatorname{distribHaarChar}_F(u)$ whenever
$u = \det \operatorname{Ad}(h)$: the Haar scaling factor of a linear
automorphism of $F^d$ is computed by
`Langlands.Global.addEquivAddHaarChar_linearPi_eq`, with the scaling of Haar
measure under multiplication supplied by `distribHaarChar_mul`. Applying it at
$g$ and at $g^{-1}$ (using `det_adjoint_inv_mul`) gives both inequalities, and
`HarmonicAnalysis.haarAbsoluteValueComparison` identifies
$\operatorname{distribHaarChar}_F$ with the residue normalized absolute value.

`exists_linearEquiv_modularCharacter` treats a subgroup $S$ of $G(F)$
represented by a smooth closed subgroup scheme $j : H \to G$ whose differential
has image $V$, with $S$ closed. Through the topological group isomorphisms
`rationalPointSubgroupHomeomorph` ($H(F) \cong S$) and
`Aubert.General.RationalPointFamily.rationalPointsAffineContinuousMulEquiv`
(rational points to affine points), the modular character of $q \in S$ equals
that of the corresponding affine point $g$ of $H$
(`Aubert.General.modularCharacter_continuousMulEquiv`). The differential of
$j$ is injective (`Lie.targetMapLinear_injective`), giving a linear
isomorphism $e : \operatorname{Lie}(H) \cong V$. The automorphism of $V$ is
$e \circ \operatorname{Ad}(g^{-1}) \circ e^{-1}$; it acts as
$\operatorname{Ad}(q^{-1})$ by the equivariance of the differential
`lieKernelHomLinear_adjoint` and `sectionsCoeffEquiv_comp`, and its
determinant is $\det \operatorname{Ad}(g^{-1}) = (\det \operatorname{Ad}(g))^{-1}$
by `LinearMap.det_conj`. The previous lemma then gives
$\Delta(q) = |\det \operatorname{Ad}(g)|_F = |\det S|_F^{-1}$.

## Main theorem

`raoParabolic` combines these with $H = P(\chi)$, $V = W_0$ and
$S = Q$. Smoothness of the parabolic scheme comes from `dynamicSmooth_ring`
applied to the representing inclusion.

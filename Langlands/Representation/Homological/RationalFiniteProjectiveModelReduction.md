# Finite projective models on rational groups and dynamic Levis

`Langlands.SmoothRep.rationalFiniteProjectiveModel_of_dimension` derives
`RationalFiniteProjectiveModelStatement.{u, v}` from the two dimension
statements in [RegularResolution](RegularResolution.md). Its inputs are
`RationalProjectiveDimensionStatement.{u, v}` and
`FiniteProjectiveModelOfDimensionStatement.{u, v}`. The first provides a
finite bound for the ambient projective dimensions on each rational group.
The second turns such a bound for a finitely generated object in a
Noetherian smooth category into a bounded resolution with finitely generated
projective terms. The reduction supplies the Noetherianity theorem and the
passage to the actual subgroups.

## Returning a resolution along an isomorphism of groups

Let $e\colon H\to G$ be a multiplicative homeomorphism and $X$ a smooth
complex representation of $G$. The groups and the carrier may lie in three
independent universes. Write $E$ for
[`pullbackEquivalence e`](../Aubert/General/CuspidalRemainderTransport.md).
Its forward functor acts by precomposing with $e$, and its inverse acts by
precomposing with $e^{-1}$. Given a projective resolution of $E(X)$ written
as an injective resolution $I$ of $E(X)^{\mathrm{op}}$,
`projectiveResolutionOfPullback` constructs one of $X$ in the same convention.

Apply $F=(E^{-1})^{\mathrm{op}}$ term by term. This equivalence preserves
binary products and hence is additive. It preserves injective objects and
is exact. Thus
[`mapInjectiveResolution`](../../Cohomology/DerivedComparison.md) yields a
resolution $J$ of $F(E(X)^{\mathrm{op}})$. The opposite of the inverse of
the unit at $X$ gives an isomorphism
$$
X^{\mathrm{op}} \longrightarrow F(E(X)^{\mathrm{op}}).
$$
Place it in degree zero and compose with the augmentation of $J$. This is a
quasi-isomorphism, and all terms and differentials of $J$ remain unchanged.

`HasFiniteProjectiveModel.of_pullback` uses this construction with the
original bound $d$. Terms above $d$ remain zero because $F$ preserves zero
objects. After reversing the opposite category, each new term has action
precomposed with $e^{-1}$. This map is surjective, so the old generating
set still generates over the new group algebra by
[`module_finite_comp_of_surjective`](../Exponents/LeviCuspidalEmbeddingProof.md).

## Rational points and the subgroup topology

`rationalFiniteProjectiveModel_of_finite` first handles every finitely
generated $X$ on $G(k)$ for a connected reductive group over a
nonarchimedean local field. The field has universe `u` and the smooth
representation carrier has universe `max u v`. Affineness and smoothness
allow the canonical point topology. The field is Hausdorff by
`BruhatTits.localField_t2Space`. The point group is Hausdorff and locally
compact by `rationalPoint_t2Space` and `rationalPoint_locallyCompactSpace`.
[`Plancherel.rationalPoints_nonarchimedeanGroup`](../Plancherel/RationalTwistStabilizer.md)
gives an open subgroup basis, so this topological group is totally
disconnected. In exactly this topology and carrier universe,
[`smoothRepNoetherianCategory`](../Exponents/SmoothRepNoetherianCategoryProof.md)
supplies Noetherianity. Apply the second dimension input to $X$ with the
bound taken from the first.

Finite length over the group algebra implies that the module is Noetherian,
hence finitely generated. This proves the rational-group clause. For any
cocharacter $\chi$, take $M$ to be `Dynamic.Affine.centralizerScheme χ`.
Its closed immersion represents the dynamic centralizer, so
[`dynamicCentralizerReductive`](../../GroupScheme/Dynamic/CentralizerReductiveProof.md)
shows that $M$ is itself connected reductive. The multiplicative homeomorphism
[`rationalPointSubgroupHomeomorph`](../../AlgebraicGeometry/PointTopology/RepresentedSubgroup.md)
identifies $M(k)$ in its own point topology with the centralizer subgroup
in the subspace topology from $G(k)$. Pull back the given finite-length
object along this map. Surjectivity preserves its finite generation. Use
`rationalFiniteProjectiveModel_of_finite` on $M(k)$, then return the model by
`HasFiniteProjectiveModel.of_pullback`. The bound for $M(k)$ may differ
from that for $G(k)$.

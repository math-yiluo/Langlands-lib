# Standard block parabolics detect `L²` cuspidality of `GL_n`: proof

This module proves the Library statement
`Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearStandardBlockL2CuspidalityStatement`
(module `Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityStatement`) by the theorem
`Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearStandardBlockL2Cuspidality`. A closing
`example` checks its type against the statement. Like the statement, the theorem is about number
fields `F : Type`, in universe `0`, where the canonical `L²` space of the statement lives.

The statement says: if `y` in canonical `L²([GL_{r+1}])` satisfies
`HasVanishingStandardBlockL2ConstantTerm F r y B` for every ordered block shape `B` of `r + 1`,
then `y` lies in `canonicalFullAEL2CuspidalSubmodule`. That is, for every proper rational
parabolic `P` the period of `φ = (canonicalL2Equiv F _).symm y` along `P` converges and vanishes
for Haar almost every point of the norm-one group `normOneSubgroup`. The hypothesis only gives the
vanishing for the parabolics whose subgroup functor is a standard upper block parabolic
`blockParabolic (Fin (r + 1)) F (standardBlockWeight B.cuts)`.

The proof follows the conjugation argument recorded in the statement's Markdown: every proper
rational parabolic of `GL_n` is conjugate under `GL_n(F)` to a standard block parabolic, and
conjugation by a rational point moves the constant term of a left `GL_n(F)`-invariant function
by a left translation, which preserves Haar-almost-everywhere vanishing. The module carries it out
for the unipotent radicals, which are the subgroups the periods integrate over.

## Periods along a subgroup functor

The period `properParabolicPositivePeriod F G hPD hG T i P φ g` of the Library integrates the
function `q ↦ φ(q g)` on the positive rational quotient over the rational quotient
`U(F) \ U(𝔸)` of the radical `U = properRationalParabolicRadicals hPD hG P`, for its mass-one
measure `normalizedRationalQuotientHaarMeasure`. The module isolates the dependence on `U`:

- `subgroupPositivePeriodIntegrand` and `subgroupPositivePeriod` define the same integrand and
  integral for any subgroup functor `U` of an affine group scheme `G` of locally finite type over
  `F` whose adelic points are closed and whose rational quotient is compact. These are the two
  instances that `normalizedRationalQuotientHaarMeasure` needs.
- `subgroupPositivePeriodIntegrand_mk`: at the class of an adelic point `n` of `U`, the integrand
  is `φ` at the class of `n g`.
- `properParabolicPositivePeriod_eq_subgroupPositivePeriod` (by `rfl`): the period along `P` is
  the subgroup period along its radical.
- `subgroupPositivePeriod_congr`: equal subgroup functors have equal periods. The proof
  substitutes the equality, so the closedness and compactness instances of the two sides need
  not be syntactically related.

## Conjugation by a rational point

For a rational point `g` of `G`, `innerNormOnePoint F G g` is the norm-one point
`rationalNormOne F G` of the rational point by which the inner automorphism `G.innerIso g`
conjugates. By `innerNormOnePoint_val` its underlying adelic point is `innerAdelicPoint F G g`
(`innerAdelicPoint_eq_rational`, module `Langlands.Automorphic.GroupSchemeConstantTermConjugation`).

`subgroupPositivePeriod_comap_innerIso`: if `U = V.comap (G.innerIso g).hom`, then for every
norm-one `x`,

`subgroupPositivePeriod U φ x = subgroupPositivePeriod V φ (innerNormOnePoint g * x)`.

The proof substitutes `U` and rewrites the right side by
`AdelicSubgroupPoints.integral_comp_rationalQuotientIso` (module
`Langlands.Global.AdelicSubgroupQuotientTransport`): integration over the rational quotient of
`V` is integration over the rational quotient of its inverse image, composed with the
measure-preserving quotient isomorphism `rationalQuotientIso` induced by `adelicSubgroupIso`.
It then compares the integrands at the class of an adelic point `n` of `U`. Write `γ` for
`innerAdelicPoint F G g`. By `affinePointsTarget_innerIso_hom`, `adelicSubgroupIso` sends `n` to
`γ n γ⁻¹`, so the right integrand is `φ` at the class of `γ n γ⁻¹ γ x = γ (n x)`. The rational
point `γ` lies in `positiveRationalSubgroup` (`rationalSubgroup_le_positiveRationalSubgroup`), and
`LeftCosetSpace.mk_subgroup_mul` removes it from the left of the class. What remains is the left
integrand `φ` at the class of `n x`.

`ae_eq_zero_comp_mul_left`: if `f` vanishes almost everywhere for the Haar measure of
`normOneSubgroup F G`, so does `x ↦ f(a x)` for every norm-one `a`. Left multiplication by `a` is
measure preserving (`measurePreserving_mul_left`), hence quasi measure preserving, and
`QuasiMeasurePreserving.ae` pulls back the almost-everywhere equality.

## Weights and their drops

A weight is a function `e : Fin n → ℤ`. The block unipotent subgroup functor
`GroupScheme.GeneralLinear.blockUnipotent (Fin n) F e` consists of the invertible matrices `x`
with `x i j = δ i j` whenever `e i ≤ e j` (`mem_blockUnipotent`).

- `weightDrops e` is the set of positions `c : Fin (n - 1)` with `e (c + 1) < e c`, and
  `mem_weightDrops` unfolds membership.
- `exists_weightDrop_of_lt`: if `a ≤ b` and `e b < e a`, some drop `c` lies in `a ≤ c < b`. The
  proof is induction on `b - a`, looking at the last step from `b - 1` to `b`.
- `le_iff_standardBlockWeight_weightDrops_le`: for an antitone weight `e`, `e a ≤ e b` holds if
  and only if `standardBlockWeight (weightDrops e) a ≤ standardBlockWeight (weightDrops e) b`.
  The standard weight of a cut set `s` at `i` is minus the number of cuts of `s` before `i`, so
  the right side compares the numbers of drops before `a` and before `b`. If `a ≤ b`, the drops
  before `a` are among those before `b`, and `e b ≤ e a` by antitonicity. Then `e a ≤ e b` holds
  exactly when `e a = e b`, exactly when no drop lies in `a ≤ c < b` (by antitonicity in one
  direction and `exists_weightDrop_of_lt` in the other), exactly when the two counts agree. If
  `b < a`, both sides hold.
- `blockUnipotent_congr`: two weights that induce the same relation `≤` between coordinates have
  the same block unipotent subgroup functor, since its membership condition only involves that
  relation.
- `blockParabolic_ne_top_of_lt`: over a field `K`, if `e a < e b` the block parabolic
  `blockParabolic (Fin n) K e` is not the whole group. The elementary matrix with entry `1` at
  `(a, b)`, given by `Matrix.TransvectionStruct`, is an invertible matrix whose `(a, b)` entry is
  not `0`, whereas `mem_blockParabolic` requires that entry to vanish.

## All proper parabolics from the standard ones

`properParabolicPositivePeriod_ae_eq_zero_of_standardBlock` works with
`G = GroupScheme.GeneralLinear.groupScheme (Fin n) F`, any central torus data `T, i`, any
function `φ` on the positive rational quotient and the dynamic parabolic input
`parabolicDynamic`. It assumes that the period of `φ` along every proper rational parabolic `Q`
with `Q = blockParabolic (Fin n) F (standardBlockWeight B.cuts)` vanishes almost everywhere, for
every ordered block shape `B` of `n`. It concludes the same for every proper rational parabolic
`P`.

1. `exists_properRationalParabolicRadicals_eq_comap` (module
   `Langlands.Automorphic.GeneralLinearParabolicCuspidalComparisonProof`) gives a rational point
   `g`, a weight `e` with `e a < e b` for some `a, b`, and the equality of the radical of `P`
   with `(blockUnipotent e).comap (G.innerIso g).hom`.
2. Sorting. `τ = Tuple.sort (fun k => -e k)` is a permutation with `-e ∘ τ` monotone
   (`Tuple.monotone_sort`), so `e' = e ∘ τ` is antitone. Let `B` be the ordered block shape with
   cut set `weightDrops e'` (`BlockShape.cutEquiv` and `cuts_cutEquiv_symm`, module
   `Langlands.Representation.Geometric.BlockShapeCuts`), and `w = standardBlockWeight B.cuts`.
   By `le_iff_standardBlockWeight_weightDrops_le`, `e'` and `w` induce the same order relation.
   In particular `w (τ⁻¹ a) < w (τ⁻¹ b)`.
3. The standard parabolic. Let `χ` be the diagonal cocharacter of `w`. Its dynamic parabolic is
   `blockParabolic w` (`parabolic_diagonalCocharacter`), which is proper by
   `blockParabolic_ne_top_of_lt`. This gives the proper rational parabolic `Q` with
   `dynamicParabolicFunctor`. Its radical is `blockUnipotent w`, by
   `rationalParabolicRadical_dynamic` (module `Langlands.Automorphic.GroupSchemeDynamicParabolicRadical`)
   and `unipotent_diagonalCocharacter` (module `Langlands.GroupScheme.Dynamic.GeneralLinearOrbit`).
4. The permutation. `blockUnipotent_eq_comap_innerIso_permPoint` (module
   `Langlands.GroupScheme.GeneralLinearPermutationConjugation`) writes `blockUnipotent e` as the
   inverse image of `blockUnipotent e'` under the inner automorphism of the permutation matrix
   `permPoint τ⁻¹`, and `blockUnipotent_congr` identifies `blockUnipotent e'` with
   `blockUnipotent w`.
5. Instances. The adelic points of `blockUnipotent e` and `blockUnipotent e'` are closed
   (`GeneralLinearBlockSemidirect.isClosed_adelicPoints_blockUnipotent`). The rational quotient of
   `blockUnipotent e'` is compact because `blockUnipotent e'` equals the radical of `Q`, whose
   rational quotient is compact by the instance `properRationalParabolicRadicalQuotientCompactSpace`
   (module `Langlands.Automorphic.GroupSchemeParabolicMeasure`). The rational quotient of
   `blockUnipotent e` is compact by
   `AdelicSubgroupPoints.rationalQuotientCompactSpace_comap`.
6. Two conjugations. Applying `subgroupPositivePeriod_comap_innerIso` for `g` and then for the
   permutation matrix, and `subgroupPositivePeriod_congr` for the radical of `Q`, gives for
   every norm-one `x`

   `period_P(φ)(x) = period_Q(φ)(π · (γ · x))`,

   where `γ = innerNormOnePoint g` and `π = innerNormOnePoint (permPoint τ⁻¹)`.
7. Conclusion. The hypothesis for `B` and `Q` says that `period_Q(φ)` vanishes almost
   everywhere. Two applications of `ae_eq_zero_comp_mul_left`, first by `π` and then by `γ`,
   give the vanishing of `period_P(φ)` almost everywhere.

## The final theorem

`generalLinearStandardBlockL2Cuspidality`: given `F`, `r`, `y` and the hypothesis, the proof
rewrites the goal by `mem_canonicalFullAEL2CuspidalSubmodule_iff` (module
`Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2`) as membership of `φ` in
`fullAEL2CuspidalLocus` for the canonical torus and component. For each proper rational parabolic
`P` this asks for two things.

- Vanishing: `properParabolicPositivePeriod_ae_eq_zero_of_standardBlock` with `n = r + 1`, whose
  hypothesis is exactly the hypothesis of the statement, shape by shape.
- Convergence: the first part of `GroupSchemeParabolicL2ClosednessStatement`, proved as
  `groupSchemeParabolicL2Closedness` (module `Langlands.Automorphic.GroupSchemeParabolicL2ClosednessProof`),
  gives almost-everywhere convergence of the period of every `L²` class along every proper
  rational parabolic. The proof supplies its hypotheses for the canonical torus and component:
  injectivity of the character restriction (`canonical_characterRestrict_injective`), finite index
  of its range (`canonical_finiteIndex`), a splitting of the torus and centrality, both from
  `isSplitComponent_canonicalComponent` (module
  `Langlands.Global.AdelicRestrictionSplitCentreCanonical`), and right invariance of the norm-one
  Haar measure (`normOneHaar_isMulRightInvariant_of_connectedReductive`, module
  `Langlands.Automorphic.GroupSchemeRestrictionFullAEL2Hilbert`).

## Dependencies

The module imports the statement module and the Library modules
`Langlands.Automorphic.GroupSchemeParabolicL2ClosednessProof`,
`Langlands.Automorphic.GroupSchemeConstantTermConjugation`,
`Langlands.Automorphic.GeneralLinearParabolicCuspidalComparisonProof`,
`Langlands.Automorphic.GroupSchemeDynamicParabolicRadical`,
`Langlands.GroupScheme.GeneralLinearPermutationConjugation`,
`Langlands.GroupScheme.Dynamic.GeneralLinearOrbit` and
`Langlands.Global.AdelicSubgroupQuotientTransport`, together with the Mathlib modules
`Mathlib.Data.Fin.Tuple.Sort` and `Mathlib.LinearAlgebra.Matrix.Transvection`.

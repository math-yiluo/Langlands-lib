# Descent of torus-compatible isomorphisms of reductive groups from an fpqc cover

The module `Langlands.GroupScheme.Reductive.TorusAdaptedCoverDescent` proves that, over a
complete local ring with finite residue field, the existence of an isomorphism compatible
with a maximal torus can be checked on an affine fpqc cover. The proof corrects the local
isomorphism by an automorphism fixing the torus pointwise before descending it.

## Main result

`Langlands.GroupScheme.exists_torusIso_of_cover`. Let `R` be a commutative ring and `I` a
maximal ideal with `Finite (R ⧸ I)` and `IsAdicComplete I R`. Let `G` and `H` be group
schemes over `Spec R` with `G` reductive. Let `T` be a relative torus over `Spec R`, let
`i : T → G` be a closed subgroup that is a fibrewise maximal torus, and let `k : T → H` be
any homomorphism. Let `U` be an object over `Spec R` with affine total space whose
structure map is flat, surjective and quasi-compact. Let `Φ : G_U ≅ H_U` be an isomorphism
of the base changes with `i_U ≫ Φ = k_U`. Then there is an isomorphism `Ψ : G ≅ H` with
`i ≫ Ψ = k`.

The pullback of `Ψ` to `U` can differ from `Φ` by the correction on `G_U`.

## Proof

The proof uses the Library's scheme-valued descent of local isomorphisms (`LocalGroupIso`,
see [LocalGroupIso](../LocalGroupIso.md)).

1. **Adjoint quotient.** `relativeAdjointQuotientExistence` (see
   [RelativeExistenceStatement](../Adjoint/RelativeExistenceStatement.md)) gives the
   relative adjoint quotient `q : G → A`. Its inner action of `A` on `G` is faithful: `A`
   is the fppf quotient of `G` by its centre, so
   `AutomorphicAction.isFaithful_of_isFppfQuotient_center` applies.
2. **Image torus.** `relativeTorusImageFactorization` (see
   [RelativeTorusImageFactorizationStatement](../Torus/RelativeTorusImageFactorizationStatement.md))
   factors `i ≫ q` as `π : T → D` followed by a closed immersion `j : D → A`. Here `D` is a
   relative torus and `π` is faithfully flat of finite presentation. The inner action
   restricted along `j` is a faithful action `aD` of `D` on `G`. For each torus point `t`,
   the point `π(t)` acts as conjugation by `i(t)`.
3. **Inner discrepancies.** `Φ` defines a family of local isomorphisms `e` over `U`
   (`LocalGroupIso.ofBaseChangeIso`). On all points it carries `i(t)` to `k(t)`
   (`LocalGroupIso.ofBaseChangeIso_toFun_comp`). Take two maps `b, c : Z → U`. The
   pulled-back isomorphisms differ by an automorphism of `G_Z` that fixes `T_Z`
   (`LocalGroupIso.comp_toBaseChangeIso_trans_symm`). By
   [TorusFixingInnerBasePoint](TorusFixingInnerBasePoint.md) that automorphism is the
   action of a single point of `D` over `Z`, applied after base change to `Z`. This gives
   `LocalGroupIso.hasInnerDiscrepancy_of_torus`: `e` has inner discrepancies valued in `D`,
   so it defines a cocycle `e.innerCocycle aD` of `U` with values in `D` (see
   [InnerDiscrepancy](../Rational/InnerDiscrepancy.md)).
4. **Vanishing.** `D` is a relative torus, so it is smooth and affine, and its special fibre
   is a torus over the field `R ⧸ I`, hence connected. `integralCocycleVanishing` (see
   [IntegralCocycleVanishing](../IntegralCocycleVanishing.md)) makes the cocycle trivial:
   it equals the coboundary of some `f : U → D`.
5. **Descent.** Twisting `e` by `f` gives an independent family `e.twist aD f`. The
   Library's `LocalGroupIso.descend` descends it to `Ψ : G ≅ H`. Points of `D` act
   trivially on torus points (`AutomorphicAction.act_comp_torus`, which uses that `π` is
   faithfully flat of finite presentation). So the twisted family still carries `i(t)` to
   `k(t)`, and `LocalGroupIso.comp_descend_hom` gives `i ≫ Ψ = k`.

## Auxiliary declarations

- `baseChangePointsEquiv_comp_baseChange_map`: projecting base-changed points commutes
  with base-changed homomorphisms.
- `AutomorphicAction.IsFaithful.baseChange`: faithfulness of an automorphic action is
  preserved by base change.
- `AutomorphicAction.baseChange_act_comp`: the condition "`π(t)` acts as conjugation by
  `i(t)`" is preserved by base change.
- `LocalGroupIso.coverPointsEquiv_comp_map`: projecting cover points commutes with
  base-changed homomorphisms.
- `LocalGroupIso.ofBaseChangeIso_toFun_comp`, `LocalGroupIso.comp_toBaseChangeIso_hom`:
  compatibility with homomorphisms from `T`, moved between an isomorphism over the cover
  and the associated family of local isomorphisms.
- `LocalGroupIso.representsDiscrepancy_of_basePointIso`: a base point whose action relates
  two pulled-back isomorphisms represents their discrepancy.
- `LocalGroupIso.comp_toBaseChangeIso_trans_symm`: two pulled-back isomorphisms that both
  carry `i` to `k` differ by an automorphism fixing the base change of `T`.
- `AutomorphicAction.act_comp_torus`: if `π` is faithfully flat of finite presentation and
  each `π(t)` acts as conjugation by `i(t)`, then every point of `D` fixes every torus
  point of `G`. The proof covers the point of `D` by points of `T` fppf-locally and uses
  that `T` is commutative.
- `LocalGroupIso.comp_descend_hom`: descending an independent family that carries `i` to
  `k` on all points gives an isomorphism that carries `i` to `k`.

## Sources

The argument is the standard one for descending isomorphisms of reductive groups that are
compatible with a maximal torus. The automorphisms of `(G, T)` that are trivial on `T` form
`T/Z_G`. The obstruction to descent is therefore a cocycle in the torus `T/Z_G`, and Lang's
theorem kills it over a complete local ring with finite residue field. For the
automorphisms of `(G, T)` see Conrad, *Reductive group schemes* (2014), Corollary 6.1.15.
The vanishing theorem used is the Library's scheme-valued form of Lang's theorem, whose
Markdown gives its sources.

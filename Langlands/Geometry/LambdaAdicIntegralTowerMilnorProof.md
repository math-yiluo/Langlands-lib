# The projection comparison for towers with finite integral cohomology

`integralTowerMilnor` proves `IntegralTowerMilnorStatement` for the canonical
map `limit.post D (H i)` of integral cohomology modules in every nonnegative
degree. Here `H i` applies `integralPushforwardCohomology P X i` to a module
placed in degree zero.

## Passage to module objects

Let `C` be the category of module objects over `integralRing P X.base.left`
in pro-étale abelian sheaves and `A` its regular module. The equivalence
`integralPushforwardCohomologyExtEquiv` identifies the additive group of
`H i N` with `Extⁱ(A,N)`. By `integralPushforwardCohomologyExtEquiv_naturality`,
the action of each coefficient map `f` corresponds to postcomposition with
`Ext.mk₀ f`. This applies in particular to all tower transitions and limit
projections.

For an epimorphic tower of pro-étale abelian sheaves, the projection from
the limit to its initial term is epic by
`Scheme.ProEt.epi_π_app_zero_of_epi_addCommGrpCat`. The theorem
`Mod.epiπAppZeroOfEpi` transfers this property to `C` using the forgetful
functor, which preserves limits and preserves and reflects epimorphisms.
Thus `CountableAB4Star.of_epi_π_app_zero` gives exact countable products in
`C`, and `epi_one_sub_of_epiπAppZeroOfEpi` makes `1 - t` epic on the product
of the levels of `D`. Here `t` shifts by one and applies the transitions.
These are the two ingredients in the product argument of Bhatt and Scholze,
*The pro-étale topology for schemes*, §3.1, Propositions 3.1.9 and 3.1.10,
printed p. 17 of arXiv:1309.1198v2 (`bhatt-scholze-2015-proetale-topology`),
used here in the category of modules.

## Bijectivity on elements

The general argument in `isIso_post_of_ext_tower` checks bijectivity of the
underlying function of the given linear map. This suffices by
`ConcreteCategory.isIso_iff_bijective`. The Ext lemmas used below come from
`WeilConjectures.Algebra.Homology.DerivedCategory.Ext.TowerLimitIso` and
apply the long exact sequence to

\[
0\longrightarrow \lim_n D_n\longrightarrow \prod_n D_n
 \xrightarrow{1-t} \prod_n D_n\longrightarrow 0.
\]

* For injectivity, a kernel element gives an Ext class whose projections
  vanish by `limit.post_π` and naturality. `ext_tower_separated` treats degree
  zero directly. By `Ext.mk₀_bijective` this class comes from a morphism
  into the limit, which is zero by `limit.hom_ext`. This avoids any need for
  a negative Ext group. In degree `q + 1`, finiteness transfers across the
  additive equivalences to the groups `Ext^q(A,Dₙ)`. For these finite groups
  `AddCommGroup.exists_sub_map_succ_eq_of_finite` solves every equation
  `xₙ - tₙ(xₙ₊₁) = yₙ` simultaneously, even when the induced transitions
  `tₙ` are not surjective. Thus `Ext.eq_zero_of_isLimit_tower` kills the class.
* For surjectivity in every degree, project an element of the target and
  transport its components to Ext. The cone relations and naturality make
  these classes compatible. `Ext.exists_comp_eq_of_isLimit_tower` lifts them
  to a class on the limit. Transporting back gives a preimage, as checked
  projection by projection using `limit.post_π` and `Concrete.limit_ext`.

In particular, writing `c` for the comparison, its inverse satisfies
`inv c ≫ (H i).map (limit.π D n) = limit.π (D ⋙ H i) n` by `IsIso.inv_comp_eq`
and `limit.post_π`.

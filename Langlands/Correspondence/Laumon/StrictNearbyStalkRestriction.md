# The restriction of the nearby stalk to the strict localization is invertible

The module `Langlands.Correspondence.Laumon.StrictNearbyStalkRestriction` proves
`Langlands.Henniart.Laumon.isIso_strictNearbyStalkRestriction`: for every commutative condensed
ring `Λ`, every chart `f : X ⟶ Spec A` with `ι : A →+* R^nr`, every geometric point
`x : Spec F ⟶ X^nr_s` of the special fibre of the chart (`F` separably closed) and every complex
`B` in the derived category of module objects over `Λ` on `X_proét`, the canonical restriction

`strictNearbyStalkRestriction Λ x B : (RΨ B)_x ⟶ (Ra_* (B|_{U}))_s`

from the stalk of the nearby cycles at `x` to the germ `(Ra_* (B|_{U}))_s` is an isomorphism.
Here `i : X^nr_s ⟶ X^nr` is the projection of the special fibre, `X^nr_(x)` is the strict
localization of `X^nr` at the geometric point `x ≫ i` and `s` its closed point,
`X^nr_η̄ = (X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_s` is the geometric generic fibre with its
projection `j : X^nr_η̄ ⟶ X^nr`, induced by the factorization `Spec Ω_s ⟶ Spec K^nr ⟶ S^nr`,
`U = X^nr_(x) ×_{X^nr} X^nr_η̄` is the strict-local geometric generic fibre and
`a : U ⟶ X^nr_(x)` is the pullback projection. This is the first half of
`Langlands.Henniart.Laumon.StrictNearbyStalkFormulaStatement`; no finiteness of the coefficients
and no hypothesis on `B` is needed.

The mathematical content is base change along the strict localization. The strict localization
`p : X^nr_(x) ⟶ X^nr` is weakly étale (Bhatt–Scholze, *The pro-étale topology for schemes*,
arXiv:1309.1198v2, Example 4.1.5), and so is its base change along the projection
`j : X^nr_η̄ ⟶ X^nr` from the geometric generic fibre of the nearby-cycles model (*loc. cit.*,
Lemma 4.1.6). For a weakly étale morphism `Y ⟶ X`, pullback identifies the slice topos
`Shv(X_proét)/Y` with `Shv(Y_proét)` (*loc. cit.*, Lemma 4.2.7). Pullback along a weakly étale
morphism is therefore restriction to a slice, which commutes with derived direct images along the
base-changed morphism. In the Library this is the derived base change theorem
`AlgebraicGeometry.ProEtale.CondensedRing.isIso_baseChangeMap_of_weaklyEtale`: for the cartesian
square formed by `p`, `j` and their fibre product, the base change map `Lp^* Rj_* ⟶ Ra_* Lb^*`
(`b` the projection `U ⟶ X^nr_η̄`) is an isomorphism of functors on all complexes.

## Proof

`strictNearbyStalkRestriction Λ x B` is defined in
`Langlands.Correspondence.Laumon.NearbyCycles` as a composite of four maps:

1. the inverse of the composition isomorphism `L(x ≫ i)^* ≅ L(i)^* ⋙ L(x)^*`
   (`AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp`), at `Rj_* Lε^* K`,
   where `K` is the pullback of `B` to `X^nr`, `i` the projection of the special fibre and `ε` the
   generic map of the model (the same morphism `X^nr_η̄ ⟶ X^nr` as `j`);
2. the composition isomorphism `L(x ≫ i)^* ≅ L(p)^* ⋙ L(s)^*` attached to the equality
   `s ≫ p = x ≫ i` (`AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq`);
3. `L(s)^*` applied to the component at `Lε^* K` of the base change map
   `AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap` of the square above;
4. `L(s)^* Ra_*` applied to the component at `K` of the inverse of the composition isomorphism
   `L(a ≫ p)^* ≅ L(j)^* ⋙ L(b)^*` attached to `b ≫ j = a ≫ p`.

The proof unfolds the definition and shows that each factor is an isomorphism. Factors 1, 2 and 4
are components of isomorphisms of functors (`NatIso.isIso_app_of_isIso`), the last one mapped by
functors (`Functor.map_isIso`). For factor 3:

- `p = Scheme.strictLocalizationToBase (strictChartPoint ι f x)` is weakly étale by
  `AlgebraicGeometry.Scheme.weaklyEtale_strictLocalizationToBase'` (module
  `Langlands.AlgebraicGeometry.StrictLocalizationWeaklyEtale`), and so is its base change
  `pullback.snd p j`, because weakly étale morphisms are stable under base change
  (`MorphismProperty.IsStableUnderBaseChange.of_isPullback`);
- applied to the flipped fibre-product square `(IsPullback.of_hasPullback p j).flip`, the theorem
  `AlgebraicGeometry.ProEtale.CondensedRing.isIso_baseChangeMap_of_weaklyEtale` shows that
  `baseChangeMap Λ` of this square is an isomorphism of functors; its component is then an
  isomorphism, and so is its image under `L(s)^*`.

The categories of module objects occurring in the definition are built from two instances of the
monoidal structure on condensed abelian sheaves that are equal by definition
(`CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` is
`Sheaf.monoidalCategory`). Instance search therefore does not match the isomorphism of factor 3
directly. The proof first applies `Functor.map_isIso` and `NatIso.isIso_app_of_isIso` with their
category arguments taken from the goal, and only then supplies the weakly étale base change
isomorphism; the same term written in one step makes the kernel's definitional check time out.

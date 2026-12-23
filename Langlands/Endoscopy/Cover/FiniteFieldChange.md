# Transitivity of the finite descent maps in a tower of fields

The statement `Langlands.Endoscopy.Cover.FiniteFieldChangeStatement`, in the module
`Langlands.Endoscopy.Cover.FiniteDescent`, concerns a tower of fields \(F \subseteq E \subseteq E'
\subseteq K\), with all four scalar towers, \(E/F\) and \(E'/F\) normal, and a commutative group
scheme \(T\) over \(\operatorname{Spec} F\). It asserts:

1. extension of scalars of characters is transitive:
   `characterExtension F E' K T (characterExtension F E E' T α) = characterExtension F E K T α`;
2. the same for cocharacters, with `cocharacterLattice.towerExtension`;
3. restriction of χ-data is transitive:
   `chiRestriction F E E' T (chiRestriction F E' K T χ) = chiRestriction F E K T χ`;
4. for a group \(W\) and \(q : W \to \operatorname{Aut}(K/F)\), the finite Weil maps are compatible:
   `finiteWeilMap F E E' (finiteWeilMap F E' K q) = finiteWeilMap F E K q`.

The theorem `Langlands.Endoscopy.Cover.finiteFieldChange` proves it. These are formal consequences
of the functoriality of base change and of restriction of automorphisms. No finiteness or
splitting hypothesis is used. Normality of \(E\) and \(E'\) over \(F\) is used only in part 4, where
`finiteWeilMap` needs it to be defined.

## Proof

- `characterExtension_characterExtension` (part 1). `characterExtension F E K T` is
  `StarActionFiniteStage.towerCharacterOf` along the base maps `algebraBaseMap`. The result is
  `StarActionFiniteStage.towerCharacterOf_towerCharacterOf` of the module
  `Langlands.GroupScheme.Torus.TowerTransitivity`, applied to
  \(\operatorname{Spec} K \to \operatorname{Spec} E' \to \operatorname{Spec} E \to \operatorname{Spec} F\).
  The compatibilities of the structure maps are `Lie.algebraBaseMap_tower` for the towers
  \(F \subseteq E \subseteq E'\), \(F \subseteq E' \subseteq K\) and \(F \subseteq E \subseteq K\), and
  `algebraBaseMap E' K ≫ algebraBaseMap E E' = algebraBaseMap E K` is `Lie.algebraBaseMap_tower`
  for \(E \subseteq E' \subseteq K\).
- `towerExtension_towerExtension` (part 2). `cocharacterLattice.towerExtension` is base change
  followed by the inverse canonical isomorphism. With the same data, the result is
  `StarActionFiniteStage.cocharacter_tower_tower` of the same module.
- `chiRestriction_chiRestriction` (part 3). By definition
  \(\chi_E(\alpha, x) = \chi(\alpha_K, x)\), where \(\alpha_K\) is the extension of \(\alpha\) and
  \(x \in E^\times\) is mapped to \(K^\times\). Unfolding both sides at \((\alpha, x)\), part 1 identifies
  the characters, and the units agree because
  \(\operatorname{algebraMap}_{E,K} = \operatorname{algebraMap}_{E',K} \circ
  \operatorname{algebraMap}_{E,E'}\) (`IsScalarTower.algebraMap_apply`).
- `finiteWeilMap_finiteWeilMap` (part 4). `finiteWeilMap F E K q w` is the restriction
  `(q w).restrictNormal E`. Both sides are compared at \(x \in E\) after the injective map
  \(\operatorname{algebraMap}_{E,K}\). Three uses of `AlgEquiv.restrictNormal_commutes` and the scalar
  tower \(E \subseteq E' \subseteq K\) reduce both sides to \((q\,w)(\operatorname{algebraMap}_{E,K}\,x)\).

# Proof of the common integral models of finite ℓ-adic diagrams

`Langlands.Henniart.Laumon.nearbyCyclesIntegralModel` proves `NearbyCyclesIntegralModelStatement`
of `Langlands.Correspondence.Laumon.NearbyCycleCoefficients`
([statement](NearbyCycleCoefficients.md)). Laumon (1987), (0.5), p. 134 gives the classical
conventions for constructible ℓ-adic complexes, in Deligne's category `D^b_c(X, ℚ̄_ℓ)`. The
common-model result proved here is not stated there; it follows from pro-étale coefficient
descent and localization at `ℓ` (see "Axioms and sources" below).

Let `X` be a noetherian scheme. Take bounded constructible `ℚ̄_ℓ`-complexes `K i` on `X` for
`i : Fin n`, and morphisms `g r : K (s r) ⟶ K (t r)` for `r : Fin m`. Then there are one finite subextension
`L ⊆ ℚ̄_ℓ` and one exponent `N`, together with:

- derived complete, bounded constructible, bounded below `𝒪_L`-complexes `K₀ i`;
- isomorphisms `e i` from the rationalization of `K₀ i` to `K i`;
- morphisms `g₀ r : K₀ (s r) ⟶ K₀ (t r)` whose rationalizations are `ℓ^N • g r` under the `e i`.

The proof uses the rational descent and the integral models of
`Langlands.Correspondence.Laumon.LadicFiniteDiagramModels`.
[Models of finite diagrams](LadicFiniteDiagramModels.md)

## Notation

As in that module, write `T_{L,Ω}` for `ProEtale.derivedExtendScalarsToPadicAlgCl X ℓ L` and
`L ⊗ᴸ_{𝒪_L} -` for `L(Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ L) X))`.
The statement's rationalization `ladicRationalization ℓ L X` is defined as the composite of
`L ⊗ᴸ_{𝒪_L} -` and `L(Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L) X))`.
The second factor is `T_{L,Ω}` by definition. So `ladicRationalization ℓ L X` and
`(L ⊗ᴸ_{𝒪_L} -) ⋙ T_{L,Ω}` agree definitionally, and the proof needs no comparison isomorphism
between them.

## The generic square lemma

`map_comp_trans_hom_eq_zsmul` is a statement about any additive functor `T : D ⥤ E` between
preadditive categories. Suppose two squares commute:

- `u ≫ c' = c ≫ n • g'` in `D`, for isomorphisms `c : P ≅ A` and `c' : Q ≅ B` and an integer `n`;
- `T g' ≫ e' = e ≫ g` in `E`, for isomorphisms `e : T A ≅ K` and `e' : T B ≅ L`.

Then the composite square commutes: `T u ≫ (T c' ≪≫ e') = (T c ≪≫ e) ≫ n • g`. Apply `T` to
the first square, then use `Functor.map_zsmul`, the linearity of composition and the second
square. The proof is a single `simp only`.

## The proof

`nearbyCyclesIntegralModel` introduces the data `ℓ`, `X`, `n`, `m`, `K`, `hK`, `s`, `t` and `g`.

1. `exists_padicSubfield_diagram_model` descends the diagram to one finite subextension `L`.
   It gives bounded constructible `L`-complexes `A i`, isomorphisms
   `e_R i : T_{L,Ω} A i ≅ K i` and morphisms `g' r : A (s r) ⟶ A (t r)` with
   `T_{L,Ω} g' r ≫ e_R (t r) = e_R (s r) ≫ g r`.
2. `exists_integral_diagram_model`, over this `L`, gives bounded constructible `𝒪_L`-complexes
   `K₀ i`, isomorphisms `e_C i : L ⊗ᴸ_{𝒪_L} K₀ i ≅ A i`, morphisms `g₀ r` and an exponent `N` with
   `(L ⊗ᴸ g₀ r) ≫ e_C (t r) = e_C (s r) ≫ ℓ^N • g' r`.
3. The witnesses are `L`, `K₀`, the isomorphisms `e i = T_{L,Ω} e_C i ≪≫ e_R i`, the morphisms
   `g₀` and `N`.
   - Each `K₀ i` is derived complete by weil-conjectures'
     `ProEtale.derivedCompleteIntegers_of_boundedConstructible`. That theorem needs
     `IsNoetherian X`.
   - Each `K₀ i` is bounded constructible by step 2.
   - Each `K₀ i` is bounded below. Weil-conjectures' `mem_boundedConstructible_iff` gives an
     interval `[a, b]` outside which the cohomology sheaves of `K₀ i` vanish. Then
     `DerivedCategory.isGE_iff` gives `(K₀ i).IsGE a`.
   - The square for `g₀ r` is `map_comp_trans_hom_eq_zsmul` for `T = T_{L,Ω}`, with the square of
     step 2 for `u`, and the square of step 1 for `g'`.

The cases `n = 0` and `m = 0` need no separate argument. For `m = 0` the induction in
`exists_padicSubfield_diagram_model` starts with no morphisms. For `n = 0` the families of
objects are empty.

The descent of step 1 needs both hypotheses `IsNoetherian X` and
`TopologicalSpace.NoetherianSpace X`. The integral models of step 2 need only the second.

## Axioms and sources

`#print axioms nearbyCyclesIntegralModel` reports `propext`, `Classical.choice` and `Quot.sound`.
The module imports `Langlands.Correspondence.Laumon.NearbyCycleCoefficients`,
`Langlands.Correspondence.Laumon.LadicFiniteDiagramModels` and the weil-conjectures module
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Constructible` (commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`), which proves
`ProEtale.derivedCompleteIntegers_of_boundedConstructible`.

- Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, `laumon-1987-fourier-weil`, SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`, (0.5), p. 134: background
  only, for the conventions on constructible ℓ-adic complexes and Deligne's category
  `D^b_c(X, ℚ̄_ℓ)`. The theorem proved here is not in this source.
- The sources of the theorem itself, for the rational descent (Hemo–Richarz–Scholbach) and the
  integral models and denominators (Bhatt–Scholze), are listed in
  [Models of finite diagrams](LadicFiniteDiagramModels.md).

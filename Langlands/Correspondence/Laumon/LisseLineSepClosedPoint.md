# Lisse lines at separably closed points

The module `Langlands.Correspondence.Laumon.LisseLineSepClosedPoint` shows that a lisse
`ℚ̄_ℓ`-sheaf whose pullback to a separably closed point has one-dimensional global sections
becomes the unit after pullback to that point, and after derived pullback along any map that
factors through it. It specializes this to the spectrum of a perfect field `k`.

## Origin

Laumon (1987), (2.1.2) and Remarque (2.1.2.1), printed p. 152: a `ℚ̄_ℓ`-sheaf on a field is the
Galois module of its fibre at a geometric point, and over a separably closed field the Galois
group is trivial, so a lisse sheaf is constant there. In the Library a lisse sheaf is an
`ℓ`-adic sheaf on the pro-étale site, and the constancy is the statement
`IsAdicLisseSheaf.exists_upperStar_iso_biproduct_unit` of weil-conjectures
(`WeilConjectures.ZetaFunction.WeilObjectOfLisseLocalGalois`): the pullback of a lisse sheaf to
`Spec Ω`, `Ω` separably closed, is a finite direct sum of copies of the unit sheaf `ℚ̄_ℓ`. The
results of this module are the rank-one case of that statement, transported to the condensed
model and to derived categories.

## Notation

`Λ` is a commutative condensed ring (`[MonObj Λ] [IsCommMonObj Λ]`) in the definitions, and the
condensed coefficient ring `ℚ̲̄_ℓ = Profinite.padicAlgClRingObj ℓ` in the statements. For
`f : Y ⟶ X`, `f^* = (f)^*⟦Λ⟧` is the pullback of module objects over `Λ` on the pro-étale sites,
and `Lf^*` its left derived functor; `f^*ᵃ` is the pullback of `ℓ`-adic sheaves. For a scheme `X`,
`E_X = (adicSheafEquivCondensedMod ℓ X).functor` sends an `ℓ`-adic sheaf to its condensed model,
a module object over `ℚ̲̄_ℓ`. `𝟙` is the unit of the category of module objects, or of its derived
category, and `M[0] = (DerivedCategory.singleFunctor _ 0).obj M` is `M` placed in degree `0`.

## Definitions

- `upperStarCompObjIsoTensorUnit Λ s x e`: from `e : x^* M ≅ 𝟙`, the isomorphism
  `(s ≫ x)^* M ≅ s^* x^* M ≅ s^* 𝟙 ≅ 𝟙`, formed by the composition isomorphism `upperStarComp`,
  `s^* e` and the inverse of the unit comparison `Functor.Monoidal.εIso` of the monoidal functor
  `s^*`.
- `leftDerivedUpperStarSingleIsoTensorUnit Λ y e`: from `e : y^* M ≅ 𝟙`, the isomorphism
  `Ly^* (M[0]) ≅ (y^* M)[0] ≅ 𝟙[0] ≅ 𝟙`, formed by `leftDerivedUpperStarIsoMapDerivedCategory` (the derived pullback is the functor
  induced by the exact functor `y^*`), `mapDerivedCategorySingleFunctor 0`, the image of `e`, and
  `DerivedCategory.singleFunctorObjUnitIso`.

## Statements

For `Ω` a separably closed field:

- `nonempty_upperStar_condensedMod_iso_tensorUnit hH x h1`: let `H` be a lisse `ℓ`-adic sheaf on
  `X` and `x : Spec Ω ⟶ X`. If the global sections of `x^*ᵃ H`
  (`adicGlobalSectionsModule ℓ (Spec Ω)`) have dimension `1` over `ℚ̄_ℓ`, then
  `x^* (E_X H) ≅ 𝟙`.
- `nonempty_leftDerivedUpperStar_single_iso_tensorUnit hH x h1 s y hy`: under the same
  hypotheses, for every `s : T ⟶ Spec Ω` and `y : T ⟶ X` with `hy : s ≫ x = y`,
  `Ly^* ((E_X H)[0]) ≅ 𝟙`.

For a perfect field `k`, with `x̄ = fieldGeometricPoint k (AlgebraicClosure k)`, the geometric
point of `Spec k` whose source is `Spec (AlgebraicClosure (AlgebraicClosure k))`:

- `exists_spec_comp_fieldGeometricPoint Ω φ`: every `Spec φ : Spec Ω ⟶ Spec k` from a
  separably closed field factors as `s ≫ x̄`.
- `nonempty_leftDerivedUpperStar_lisseComplex_iso_tensorUnit Ω ℓ G hG φ`: if the stalk
  `LisseMonodromy.StalkSpace x̄ G` of a lisse sheaf `G` on `Spec k` has dimension `1`, then for
  every separably closed `Ω` and `φ : k →+* Ω`, the derived pullback of
  `(lisseComplex ℓ (Spec k) G).obj` (the condensed model of `G` in degree `0`) along `Spec φ` is
  isomorphic to the unit.

## Proofs

- `nonempty_upperStar_condensedMod_iso_tensorUnit`: by
  `IsAdicLisseSheaf.exists_upperStar_iso_biproduct_unit`, `x^*ᵃ H ≅ ⨁_{i < r} ℚ̄_ℓ` for some `r`;
  `finrank_adicGlobalSections_of_iso_biproduct`
  (`Langlands.Correspondence.Laumon.GeometricPointCoefficientSections`) computes the dimension of
  the global sections as `r`, so `r = 1`. The isomorphism is then
  `x^* (E_X H) ≅ E(x^*ᵃ H) ≅ E(⨁_{Fin 1} ℚ̄_ℓ) ≅ E(ℚ̄_ℓ) ≅ 𝟙`, by the inverse of
  `adicUpperStarCompCondensedModIso` (pullback commutes with the condensed model),
  `biproductUniqueIso`, and `adicSheafEquivCondensedModTensorUnitIso`.
- `nonempty_leftDerivedUpperStar_single_iso_tensorUnit`: substitute `y = s ≫ x` and compose the
  two definitions above.
- `exists_spec_comp_fieldGeometricPoint`: `AlgebraicClosure (AlgebraicClosure k)` is algebraic
  over `k`, hence separable since `k` is perfect, so `IsSepClosed.lift` gives a `k`-algebra map
  `ψ` into `Ω` (with the algebra structure of `φ`), and `s = Spec ψ`. The equation reduces, after
  unfolding `fieldGeometricPoint` and `Scheme.FiniteEtale.pointOfAlgebra` and combining
  `Spec.map`, to `ψ ∘ algebraMap = φ`, which is `ψ.commutes`.
- `nonempty_leftDerivedUpperStar_lisseComplex_iso_tensorUnit`: factor `Spec φ = s ≫ x̄` and
  apply `nonempty_leftDerivedUpperStar_single_iso_tensorUnit` to `G.obj`, `x̄` and `s`. The
  stalk `LisseMonodromy.StalkSpace x̄ G` agrees definitionally with the global sections of
  `x̄^*ᵃ G.obj`, and `(lisseComplex ℓ _ G).obj` is by definition `(E G.obj)[0]`.

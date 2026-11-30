# Composite coefficient changes and the push comparison

Module `Langlands.Correspondence.Laumon.CoefficientChangePushHom`. It proves that the push
comparisons of derived extensions of scalars compose along a composite coefficient change,
for an arbitrary morphism of schemes and with no flatness assumption.

## Setting

Let `Λ`, `Λ'`, `Λ''` be commutative condensed rings (commutative monoid objects in sheaves of
abelian groups on `Profinite`), and `a : Λ ⟶ Λ'`, `b : Λ' ⟶ Λ''`, `c : Λ ⟶ Λ''` monoid
morphisms with `a ≫ b = c`. On a scheme `Y`, write `T_a = L(Mod.extendScalars (coefficientMap a Y))`
for the left derived extension of scalars along `a` on derived categories of pro-étale modules,
and `C_Y = coefficientChangeCompIso a b c hc Y : T_c ≅ T_a ⋙ T_b` for the transitivity
isomorphism, which the module `Langlands.Correspondence.Laumon.NearbyCycleCoefficients` defines
from weil-conjectures' `Mod.derivedExtendScalarsCompIso`.

For a morphism of schemes `h : X ⟶ Y`, weil-conjectures defines

- `derivedUpperStarExtendScalarsIso a h : Lh^* ⋙ T_a ≅ T_a ⋙ Lh^*`, the comparison of derived
  pullback and extension of scalars, written `P_a` below;
- `derivedUpperStarExtendScalarsPushHom a h : Rh_* ⋙ T_a ⟶ T_a ⋙ Rh_*`, the push comparison,
  written `π_a`. It is by definition the mate of `P_a.inv` along the adjunctions
  `Lh^* ⊣ Rh_*` (`derivedUpperStarLowerStarAdjunction`) for `Λ` and `Λ'`.

## Results

**`CategoryTheory.mateEquiv_app_comp_of_iso`** is a lemma about arbitrary categories. Let
`Lj ⊣ Rj`, `Lj' ⊣ Rj'`, `Lj'' ⊣ Rj''` be adjunctions between categories `CT ⇄ CG`,
`CT' ⇄ CG'`, `CT'' ⇄ CG''`, with horizontal functors `TaT, TaG` (unprimed to primed),
`TbT, TbG` (primed to double primed) and `TcT, TcG` (unprimed to double primed), and isomorphisms

    Pa : Lj ⋙ TaG ≅ TaT ⋙ Lj',   Pb : Lj' ⋙ TbG ≅ TbT ⋙ Lj'',   Pc : Lj ⋙ TcG ≅ TcT ⋙ Lj'',
    CT : TcT ≅ TaT ⋙ TbT,         CG : TcG ≅ TaG ⋙ TbG.

Suppose that for every `K`,

    Pc.hom_K = CG.hom_{Lj K} ≫ TbG(Pa.hom_K) ≫ Pb.hom_{TaT K} ≫ Lj''(CT.inv_K).

Then for every `E` in `CG`, writing `mate` for `mateEquiv` along the given adjunctions,

    mate(Pc.inv)_E ≫ Rj''(CG.hom_E) = CT.hom_{Rj E} ≫ TbT(mate(Pa.inv)_E) ≫ mate(Pb.inv)_{TaG E}.

**`Langlands.Henniart.Laumon.derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso`**
states that the pullback comparisons compose: for `h : X ⟶ Y` and `K` on `Y`,

    (P_c)_K = (C_X).hom_{Lh^* K} ≫ T_b((P_a)_K) ≫ (P_b)_{T_a K} ≫ Lh^*((C_Y).inv_K).

This is weil-conjectures' `derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp`,
restated with `coefficientChangeCompIso` in place of `Mod.derivedExtendScalarsCompIso`.

**`Langlands.Henniart.Laumon.derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso`**
states that the push comparisons compose: for `h : X ⟶ Y` and `E` on `X`,

    (π_c)_E ≫ Rh_*((C_X).hom_E) = (C_Y).hom_{Rh_* E} ≫ T_b((π_a)_E) ≫ (π_b)_{T_a E}.

## Proofs

`mateEquiv_app_comp_of_iso`. First the hypothesis is inverted: at `K = Rj E`,
`Pc.inv ≫ CG.hom = Lj''(CT.hom) ≫ Pb.inv ≫ TbG(Pa.inv)`. Both sides of the conclusion are
morphisms into `Rj''(…)`, so it suffices to compare their transposes along `Lj'' ⊣ Rj''`
(injectivity of `(adj''.homEquiv _ _).symm`). The transposes are computed with
`Adjunction.homEquiv_counit`, the naturality of the counit of `Lj'' ⊣ Rj''`, Mathlib's
`mateEquiv_counit` for `Pc.inv`, `Pb.inv` and `Pa.inv`, the naturality of `CG.hom` and of
`Pb.inv`, and the inverted hypothesis.

`derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso` is the weil-conjectures
theorem as it stands. The isomorphism `coefficientChangeCompIso` is
`Mod.derivedExtendScalarsCompIso` computed with the symmetric structure
`proEtSheafSymmetricCategory Y`, whose braiding is written differently from that of the
instance `sheafSymmetricCategory Y` used by weil-conjectures; the two are definitionally equal,
and Lean accepts the weil-conjectures term at the restated type.

`derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso` is
`mateEquiv_app_comp_of_iso` applied to the adjunctions `Lh^* ⊣ Rh_*` for `Λ`, `Λ'`, `Λ''`, the
isomorphisms `P_a`, `P_b`, `P_c` along `h` and the transitivity isomorphisms `C_X`, `C_Y`, with
the composition of the pullback comparisons as hypothesis. The push comparisons are the mates
in the conclusion by their definition.

## Imports

The module imports `Langlands.Correspondence.Laumon.NearbyCycleCoefficients` (for
`coefficientChangeCompIso`) and `WeilConjectures.WeilSheaf.SmoothPurityCoefficientPullComp`
(for `derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp`). Like the first of these,
it removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric` and makes `HasDerivedCategory.ofIsGrothendieckAbelian` a
local instance.

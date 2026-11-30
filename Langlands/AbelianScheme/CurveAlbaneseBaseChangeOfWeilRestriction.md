# Base change of the Albanese property of a curve, from Weil restrictions

The module `Langlands.AbelianScheme.CurveAlbaneseBaseChangeOfWeilRestriction`
proves that the Albanese property of a curve
(`Langlands.AbelianScheme.IsAlbanese`, in
`Langlands/AbelianScheme/CurveAlbanese.lean`) is preserved by base change
along any morphism `g : S' ⟶ S` along which abelian schemes have Weil
restrictions that are abelian schemes. Its last theorem,
`curveAlbaneseBaseChange_of_weilRestriction`, proves the implication

```text
FiniteSeparableWeilRestrictionStatement.{u} → CurveAlbaneseBaseChangeStatement.{u}
```

between the two propositions of
`Langlands/AbelianScheme/FiniteSeparableWeilRestrictionStatement.lean` and
`Langlands/AbelianScheme/CurveAlbaneseBaseChangeStatement.lean`. The module
proves neither proposition by itself.

Everything lives in the namespace
`Langlands.AbelianScheme.CurveAlbaneseWeilRestriction`. Objects of
`Over S` carry the cartesian monoidal structure given by fibre products, so
`T ⊗ T'` is `T ×_S T'`. `P` below stands for the base change functor
`Over.pullback g : Over S ⥤ Over S'`. This functor preserves finite
products, and `μ P T T' : P T ⊗ P T' ⟶ P (T ⊗ T')` and
`ε P : 𝟙_ ⟶ P 𝟙_` are its structure isomorphisms as a monoidal functor.

## The Weil restriction map

Fix abelian schemes `R` over `S` and `B'` over `S'` and a homomorphism
`ε : (baseChange g).obj R ⟶ B'`, that is `ε : R ×_S S' ⟶ B'`.

- `weilMap g ε T p` (a definition, an `abbrev`): for `T : Over S` and an
  `S`-morphism `p : T ⟶ R.X`, the `S'`-morphism
  `(Over.pullback g).map p ≫ (groupHom ε).hom.hom : T ×_S S' ⟶ B'`, which is
  the base change of `p` followed by `ε`. In Bosch, Lütkebohmert and
  Raynaud, *Néron models*, §7.6 (printed p. 191), `R` is the Weil
  restriction `Res_{S'/S} B'` with counit `ε` exactly when `weilMap g ε T`
  is bijective for every `T`. This is the bijection of
  `FiniteSeparableWeilRestrictionStatement`.
- `weilMap_comp`: `weilMap g ε T₁ (h ≫ p) = P.map h ≫ weilMap g ε T p`
  (naturality in `T`).
- `weilMap_toUnit_one`: the unit section of `R` goes to the unit section of
  `B'`, that is, `weilMap g ε T (toUnit T ≫ η[R.X])` equals
  `toUnit (P T) ≫ η[B'.X]`. The proof combines
  `Functor.Monoidal.toUnit_ε` with the fact that `ε` preserves units. The
  unit of the base change `R ×_S S'` is `ε P ≫ P.map η[R.X]` by definition.
- `isMonHom_of_weilMap`: suppose `weilMap g ε T` is bijective for every `T`,
  `J` is an abelian scheme over `S` and `f' : J ×_S S' ⟶ B'` is a
  homomorphism. Then every `S`-morphism `α : J.X ⟶ R.X` with
  `weilMap g ε J.X α = (groupHom f').hom.hom` is a homomorphism
  (`IsMonHom α`). Each of the two identities is checked after `weilMap`,
  using injectivity at `𝟙_ (Over S)` for the unit and at `J.X ⊗ J.X` for the
  multiplication. Both sides are composed on the left with the isomorphism
  `ε P` or `μ P J.X J.X`. Then the identities follow from `weilMap_comp`,
  from the naturality of `μ P` (`Functor.LaxMonoidal.μ_natural`), and from
  the fact that `ε` and `f'` are homomorphisms. The unit and the
  multiplication of a base change are `ε P ≫ P.map η` and
  `μ P ≫ P.map μ` by definition.

## Vanishing on the diagonal in `Over S`

`lift_id_comp_eq_iff`: for `X : Over S`, a monoid object `Y` and
`k : X ⊗ X ⟶ Y`,
`lift (𝟙 X) (𝟙 X) ≫ k = toUnit X ≫ η[Y]` holds exactly when
`pullback.diagonal X.hom ≫ k.left = X.hom ≫ η[Y].left`. The two sides are
related by `Over.OverMorphism.ext`. Both equations are the same equation of
underlying morphisms of schemes, because `(lift (𝟙 X) (𝟙 X)).left` is the
diagonal `pullback.lift (𝟙 _) (𝟙 _) _` and `(toUnit X).left` is `X.hom`.
This is the condition "vanishing on the diagonal" of `IsAlbanese`.

## The base change theorem

`isAlbanese_baseChange g hW c J F hJ` assumes that `hW` holds: every abelian
scheme `B'` over `S'` has an abelian scheme `R` over `S` and a homomorphism
`ε : R ×_S S' ⟶ B'` with `weilMap g ε T` bijective for all `T`. It also
assumes `IsAlbanese c J F` for a scheme `c : C ⟶ S`. Write
`c' = pullback.snd c g : C ×_S S' ⟶ S'` and `J' = (baseChange g).obj J`.
The conclusion is that some `F' : C' ×_{S'} C' ⟶ J'` satisfies the two
conclusions of `CurveAlbaneseBaseChangeStatement`, with a general `g` in
place of `Spec.algebraMap L L'`. These are:

1. `F' ≫ pullback.fst J.X.hom g` equals the canonical map
   `pullback.map … : C' ×_{S'} C' ⟶ C ×_S C` followed by `F`;
2. `IsAlbanese c' J' F'`.

The theorem has no hypothesis on `c`. Smoothness, properness and geometric
connectedness of the curve are not used.

### Proof

Let `X = Over.mk c`. Then `X ⊗ X` has underlying scheme `pullback c c`, and
`P X` is `Over.mk c'`. Since `F ≫ J.X.hom = pullback.fst c c ≫ c`, `F` is
the underlying morphism of a morphism `FX : X ⊗ X ⟶ J.X` of `Over S`. By
`lift_id_comp_eq_iff`, `FX` vanishes on the diagonal. Put
`F' = (μ P X X ≫ P.map FX).left`.

- First component: `(P.map FX).left ≫ pullback.fst _ g` is
  `pullback.fst _ g ≫ F` (`pullback.lift_fst`). The morphism
  `(μ P X X).left ≫ pullback.fst _ g` is the canonical map `pullback.map …`,
  checked on both projections with Mathlib's
  `Over.μ_pullback_left_fst_fst` and `Over.μ_pullback_left_fst_snd`.
- `F' ≫ J'.X.hom = pullback.fst c' c' ≫ c'` is the commutativity `Over.w`
  of the morphism `μ P X X ≫ P.map FX` of `Over S'`.
- Vanishing on the diagonal: by `Functor.Monoidal.lift_μ`,
  `lift (𝟙 (P X)) (𝟙 (P X)) ≫ μ P X X = P.map (lift (𝟙 X) (𝟙 X))`. Hence
  `lift 𝟙 𝟙 ≫ μ P X X ≫ P.map FX` equals
  `P.map (toUnit X ≫ η[J.X]) = toUnit (P X) ≫ ε P ≫ P.map η[J.X]`
  (`Functor.Monoidal.toUnit_ε`). The last morphism is
  `toUnit (P X) ≫ η[J'.X]`. Conclude with `lift_id_comp_eq_iff`.
- Universal property: let `B'` be an abelian scheme over `S'` and
  `φ' : C' ×_{S'} C' ⟶ B'` an `S'`-morphism vanishing on the diagonal. It
  underlies a morphism `φX : P X ⊗ P X ⟶ B'.X` that vanishes on the
  diagonal. Take `R` and `ε` from `hW B'`. By surjectivity of `weilMap` at
  `X ⊗ X`, there is `φ0 : X ⊗ X ⟶ R.X` with
  `weilMap g ε (X ⊗ X) φ0 = δ P X X ≫ φX`, where `δ P X X` is the inverse
  of `μ P X X`.
  - `φ0` vanishes on the diagonal. By injectivity of `weilMap` at `X`, it
    suffices to compare `weilMap g ε X (lift 𝟙 𝟙 ≫ φ0)` with
    `weilMap g ε X (toUnit X ≫ η[R.X])`. Using `weilMap_comp`,
    `Functor.Monoidal.lift_μ` and `μ ≫ δ = 𝟙`, the first is
    `lift 𝟙 𝟙 ≫ φX`. By `weilMap_toUnit_one` the second is
    `toUnit (P X) ≫ η[B'.X]`. These agree because `φX` vanishes on the
    diagonal.
  - The Albanese property of `(J, F)` applied to `R` and `φ0.left` gives a
    unique homomorphism `f : J ⟶ R` with `F ≫ hom f = φ0.left`. The
    homomorphism for `φ'` is `(baseChange g).map f ≫ ε`. Its underlying
    morphism of `Over S'` is `weilMap g ε J.X (groupHom f).hom.hom`, so
    `F'` followed by it is
    `μ P X X ≫ weilMap g ε (X ⊗ X) (FX ≫ (groupHom f).hom.hom)`
    (`weilMap_comp`). Since `FX ≫ (groupHom f).hom.hom = φ0`, that is
    `μ P X X ≫ δ P X X ≫ φX = φX`.
  - Uniqueness: let `h' : J' ⟶ B'` be a homomorphism with
    `F' ≫ hom h' = φ'`. By surjectivity at `J.X`, there is
    `α : J.X ⟶ R.X` with `weilMap g ε J.X α = (groupHom h').hom.hom`. By
    `isMonHom_of_weilMap`, `α` is a homomorphism, so
    `a = Additive.ofMul (Grp.homMk α) : J ⟶ R` is a homomorphism of abelian
    schemes with `hom a = α.left`.
    Injectivity at `X ⊗ X` gives `FX ≫ α = φ0`: after `weilMap`, both sides
    are `P.map FX ≫ weilMap g ε J.X α`. Indeed `μ P X X` followed by that
    morphism is `φX`, by the hypothesis on `h'`. So `F ≫ hom a = φ0.left`,
    and uniqueness in the Albanese property of `(J, F)` gives
    `a = f`. Then `(groupHom h').hom.hom`, which is
    `weilMap g ε J.X α`, equals `weilMap g ε J.X (groupHom f).hom.hom`, the
    underlying morphism of `(baseChange g).map f ≫ ε`. By `Grp.hom_ext`,
    `h' = (baseChange g).map f ≫ ε`.

This is the Weil restriction argument described in
`Langlands/AbelianScheme/CurveAlbaneseBaseChangeStatement.md`. Under the
bijection of Bosch, Lütkebohmert and Raynaud, *Néron models*, §7.6 (printed
p. 191), homomorphisms `J ×_S S' ⟶ B'` correspond to homomorphisms
`J ⟶ Res_{S'/S} B'`.

## The implication

`curveAlbaneseBaseChange_of_weilRestriction` applies
`isAlbanese_baseChange` with `g = Spec.algebraMap L L'`. The hypothesis `hW`
is `FiniteSeparableWeilRestrictionStatement` for the finite separable
extension `L → L'`. The hypotheses `IsSmoothProperCurve c` of
`CurveAlbaneseBaseChangeStatement` are not used.

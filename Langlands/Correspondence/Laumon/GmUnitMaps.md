# Morphisms to the punctured line from units

For a field `k`, the punctured line `𝔾_m = gmOpen k` of
`Langlands.Correspondence.Laumon.TameCovers` is the basic open `x ≠ 0` of the affine line. A
morphism from a scheme `X` to `𝔾_m` is the same as a morphism `X ⟶ Spec k` together with a unit
of `Γ(X, 𝒪)`, the pullback of the coordinate `gmCoordinate k`. The module
`Langlands.Correspondence.Laumon.GmUnitMaps` constructs the morphism attached to such a pair,
proves that a morphism to `𝔾_m` is determined by its structure morphism and the pullback of the
coordinate, treats morphisms from the spectrum of a ring, and computes these data for the map
`puncturedEndToGm k e` of a punctured end trait. These are elementary consequences of the
universal property of the affine line (Mathlib's `AffineSpace.homOfVector` and
`AffineSpace.hom_ext`); no published statement is followed.

## Statements

Let `k` be a field and `X` a scheme.

- `range_subset_range_gmι_of_isUnit`: a morphism `g : X ⟶ 𝔸¹_k` such that the pullback of the
  coordinate `lineCoordinate k` is a unit of `Γ(X, ⊤)` has range contained in the range of the
  inclusion `(gmOpen k).ι`.
- `gmUnitHom k f a ha : X ⟶ gmOpen k`, for `f : X ⟶ Spec k`, `a : Γ(X, ⊤)` and `ha : IsUnit a`:
  the lift through `(gmOpen k).ι` of the morphism `AffineSpace.homOfVector f (fun _ => a)`
  (`gmUnitHom_ι`). Its composite with `gmStructure k` is `f` (`gmUnitHom_comp_gmStructure`) and
  it pulls `gmCoordinate k` back to `a` (`gmUnitHom_appTop_gmCoordinate`).
- `gm_hom_ext`: two morphisms `g, h : X ⟶ gmOpen k` with `g ≫ gmStructure k = h ≫ gmStructure k`
  and the same pullback of `gmCoordinate k` are equal.
- `eq_gmUnitHom_self`: every `g : X ⟶ gmOpen k` is `gmUnitHom k (g ≫ gmStructure k) a _` with
  `a` the pullback of `gmCoordinate k` along `g`.
- `comp_gmUnitHom`: for `g : X' ⟶ X`, `g ≫ gmUnitHom k f a ha` is the morphism attached to
  `g ≫ f` and the pullback of `a` along `g`.
- `gmSpecHom φ a : Spec A ⟶ gmOpen k`, for a commutative ring `A` (in the universe of `k`), a
  ring homomorphism `φ : k →+* A` and a unit `a : Aˣ`: the morphism attached to `Spec φ` and the
  global section corresponding to `a`. Its composite with `gmStructure k` is `Spec φ`
  (`gmSpecHom_comp_gmStructure`) and it pulls `gmCoordinate k` back to the section
  `(Scheme.ΓSpecIso A).inv a` (`gmSpecHom_appTop_gmCoordinate`).
- `specMap_comp_gmSpecHom`: for `ψ : A →+* B`,
  `Spec ψ ≫ gmSpecHom φ a = gmSpecHom (ψ.comp φ) (Units.map ψ a)`.
- `gmSpecHom_injective`: if `gmSpecHom φ a = gmSpecHom φ' a'` then `φ = φ'` and `a = a'`.
- `exists_eq_gmSpecHom`: every morphism `Spec A ⟶ gmOpen k` is `gmSpecHom φ a` for some `φ` and
  `a`.
- `lineCoordinate_pullback_isoSpecPolynomial_inv`: the inverse of weil-conjectures's
  `affineLine.isoSpecPolynomial k : 𝔸¹_k ≅ Spec k[X]` pulls `lineCoordinate k` back to the global
  section of `Spec k[X]` corresponding to `X`.
- `puncturedEndToGm_comp_gmStructure`: for an end `e`, `puncturedEndToGm k e ≫ gmStructure k` is
  `Spec` of the constants `k → endRing k → endField k`.
- `puncturedEndToGm_appTop_gmCoordinate`: `puncturedEndToGm k e` pulls `gmCoordinate k` back to
  the section corresponding to `endLineCoordinate k e`, the element `t ^ ε` of the end field.

## Proofs

- `range_subset_range_gmι_of_isUnit`: the preimage of `gmOpen k`, a basic open, is the basic open
  of the pullback of the coordinate (`Scheme.preimage_basicOpen_top`), which is everything when
  that pullback is a unit (`Scheme.basicOpen_of_isUnit`).
- `gmUnitHom` and its three lemmas: `IsOpenImmersion.lift` with the previous lemma,
  `AffineSpace.homOfVector_over` and `AffineSpace.homOfVector_appTop_coord`.
- `gm_hom_ext`: after composition with the monomorphism `(gmOpen k).ι` this is
  `AffineSpace.hom_ext`. `eq_gmUnitHom_self` and `comp_gmUnitHom` follow from it and the lemmas
  on `gmUnitHom`.
- `specMap_comp_gmSpecHom`: by `gm_hom_ext`, with the naturality of `Scheme.ΓSpecIso` for the
  coordinate.
- `gmSpecHom_injective`: composing with `gmStructure k` gives `Spec φ = Spec φ'`, and `Spec` is
  faithful; pulling back the coordinate and applying `Scheme.ΓSpecIso` gives `a = a'`.
- `exists_eq_gmSpecHom`: take for `φ` the ring homomorphism of the morphism
  `g ≫ gmStructure k : Spec A ⟶ Spec k` (`Spec.preimage`) and for `a` the unit corresponding to
  the pullback of the coordinate, a unit because `gmCoordinate k` is one
  (`gmCoordinate_isUnit`); then apply `gm_hom_ext`.
- `lineCoordinate_pullback_isoSpecPolynomial_inv`: by the definition of the isomorphism through
  `AffineSpace.SpecIso` and `MvPolynomial.uniqueAlgEquiv`.
- `puncturedEndToGm_comp_gmStructure`, `puncturedEndToGm_appTop_gmCoordinate`: unfold
  `puncturedEndToGm` as the lift of `puncturedEndToLine k e`, which is `Spec` of the evaluation
  `k[X] → endField k` at `t ^ ε` followed by the inverse of `affineLine.isoSpecPolynomial k`;
  the structure morphism is computed by `affineLine.isoSpecPolynomial_inv_over` and the coordinate
  by the previous lemma.

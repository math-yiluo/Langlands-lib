# Isotypic components of finite coverings: base change and extension by zero

The module `Langlands.AlgebraicGeometry.EtaleIsotypicExtensionByZero` studies the isotypic
components of the direct image of the constant sheaf along a finite covering with a group
action, for sheaves of `Λ`-modules on the small étale site. Here `Λ` is a commutative ring in
universe `u + 1`.

Setting: `π : N ⟶ X` is a morphism of schemes and `G` is a finite additive commutative group
acting on `N` over `X` through `σ : G → (N ⟶ N)` with `σ g ≫ π = π`. The order of `G` is
invertible in `Λ` and `χ : AddChar G Λ` is a character. Pulling back sections along `σ g` is the
endomorphism `σ_g^♯ = lowerStarConstantSheafEndOfOver π (σ g) _` of `π_* Λ`. The weil-conjectures
module `WeilConjectures.SixFunctors.Finite.Isotypic` defines the idempotent

`e_χ = isotypicIdempotent π σ hσ χ = |G|⁻¹ ∑_g χ(-g) σ_g^♯`

of `π_* Λ`. The `χ`-isotypic component is its image `image e_χ`.

## Main results

All declarations are in the namespace `Langlands.AlgebraicGeometry`.

| Declaration | Statement |
| --- | --- |
| `AddChar.sum_eq_zero_of_isUnit_sub_one` | `∑_g χ(g) = 0` when `χ(c) - 1` is a unit for some `c` |
| `isZero_sheafFiber_image_isotypicIdempotent` | stalk of `image e_χ` is zero at a geometric point with one geometric point above it |
| `upperStarImageIsotypicIdempotentIso` | `j^*(image e_χ) ≅ image e'_χ` for a cartesian square with `π` finite |
| `isIso_counit_app_image_isotypicIdempotent` | counit `j_! j^*(image e_χ) ⟶ image e_χ` is an isomorphism |
| `nonempty_iso_openImmersionLowerShriek_image_isotypicIdempotent_of_iso` | `F ≅ image e'_χ` implies `j_! F ≅ image e_χ` |

### Zero stalks at totally ramified points

`isZero_sheafFiber_image_isotypicIdempotent` assumes that `π` is finite, that `σ` is additive
(`σ (a + b) = σ a ≫ σ b`) and that `χ(c) - 1` is a unit for some `c`. Let `x` be a geometric
point of `X` with values in an algebraically closed field `Ω` such that the geometric fibre
`Scheme.Hom.GeometricFiber π x` has exactly one element. Then the stalk of `image e_χ` at `x` is
zero.

Proof, as implemented:

- `isIso_sheafFiber_map_ε_of_unique`: the unit `ε : Λ ⟶ π_* Λ` is an isomorphism on the stalk
  at `x`. The stalk of `π_* Λ` at `x` maps to the product of the stalks of `Λ` at the points of
  the geometric fibre (`Etale.stalkRestrict`). With one point in the fibre this product is a
  single factor, and the weil-conjectures instance `isIso_sheafFiber_map_ε_comp_stalkRestrict`
  gives the claim.
- `ε_lowerStar_comp_lowerStarConstantSheafEndOfOver`: `ε ≫ σ_g^♯ = ε`. Hence every `σ_g^♯` is
  the identity on the stalk at `x`.
- So `e_χ` acts on the stalk by `|G|⁻¹ ∑_g χ(-g)`, which is zero by
  `AddChar.sum_eq_zero_of_isUnit_sub_one` (multiplication by `χ(c)` permutes the sum, and
  `χ(c) - 1` is a unit). As `image.ι e_χ ≫ factorThruImage e_χ` is the identity of `image e_χ`
  (`image_ι_comp_factorThruImage_isotypicIdempotent`), the identity of the stalk of
  `image e_χ` factors through the stalk map of `e_χ` and is zero.

### Base change

Section `Restriction`: for a commutative square `j' ≫ π = p = π' ≫ j` with `j : U ⟶ X`,
`π' : N' ⟶ U`, `j' : N' ⟶ N`:

- `isotypicRestriction` is the map `π_* Λ ⟶ j_* π'_* Λ` restricting sections along `j'`
  (`lowerStarConstantSheafMapOfOver` followed by the composition isomorphism
  `(π' ≫ j)_* ≅ j_* π'_*`).
- `isotypicBaseChange` is its adjoint `j^* π_* Λ ⟶ π'_* Λ`.
- `lowerStarConstantSheafEndOfOver_comp_isotypicRestriction` and
  `upperStar_map_lowerStarConstantSheafEndOfOver_comp_isotypicBaseChange`: if `σ' ≫ j' = j' ≫ σ`
  for endomorphisms `σ` of `N` over `X` and `σ'` of `N'` over `U`, these maps intertwine
  `σ^♯` and `σ'^♯`.
- `isotypicBaseChange_eq`: for a cartesian square, `isotypicBaseChange` equals the base change
  map `Etale.baseChangeMap` at `Λ` followed by `π'_*` of the inverse of the monoidal unit
  isomorphism `j'^* Λ ≅ Λ`. The proof writes `isotypicRestriction` through the unit of
  `j'^* ⊣ j'_*` and uses the naturality of the counit of `j^* ⊣ j_*`.
- `isIso_isotypicBaseChange`: when `π` is finite, `isotypicBaseChange` is an isomorphism, by the
  finite base change theorem `Etale.isIso_baseChangeMap_of_isFinite` of weil-conjectures
  (`WeilConjectures.SixFunctors.Finite.BaseChange`).

Section `ImageBaseChange`: given a cartesian square `IsPullback j' π' π j` with `π` finite and
actions `σ` on `N` over `X`, `σ'` on `N'` over `U` with `σ' g ≫ j' = j' ≫ σ g`:

- `upperStar_map_isotypicIdempotent_comp_isotypicBaseChange`: `j^* e_χ` and the idempotent
  `e'_χ = isotypicIdempotent π' σ' hσ' χ` are conjugate by `isotypicBaseChange`.
- `upperStarImageIsotypicIdempotentIso : j^*(image e_χ) ≅ image e'_χ`. The functor `j^*` is
  exact and preserves images (`Abelian.PreservesImage.iso`), and the general
  `imageIsoOfComp` identifies the images of two endomorphisms that are conjugate by an
  isomorphism, in an abelian category.

The morphism `j` is arbitrary here; it need not be an open immersion.

### Extension by zero

Section `ExtensionByZero`: `π` is finite and `j : U ⟶ X` is an open immersion.

- `isIso_counit_app_image_isotypicIdempotent`: assume `σ` additive, `χ(c) - 1` a unit, and
  `hfib`: for every geometric point `x` of `X` whose image is not in the range of `j`, the
  geometric fibre of `π` over `x` has a unique element. Then the counit of
  `j_! ⊣ j^*` (`Etale.openImmersionLowerShriekUpperStarAdjunction`) at `image e_χ` is an
  isomorphism. The proof checks stalks at the geometric points `X.algClosurePoint s`
  (`Scheme.isIso_of_isIso_sheafFiber_map`). For `s` in the range of `j`, the point lifts to
  `U` and the counit becomes an isomorphism after `j^*` (triangle identity; the unit of
  `j_! ⊣ j^*` is an isomorphism). For `s` outside the range, both stalks are zero: that of
  `image e_χ` by the zero-stalk theorem, that of `j_! j^*(image e_χ)` by
  `Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj`.
- `nonempty_iso_openImmersionLowerShriek_image_isotypicIdempotent_of_iso`: in addition let
  `IsPullback j' π' π j` with an action `σ'` compatible with `σ`. For a sheaf `F` on `U` and an
  isomorphism `F ≅ image e'_χ`, there is an isomorphism `j_! F ≅ image e_χ`. It is `j_!` applied
  to `F ≅ image e'_χ ≅ j^*(image e_χ)`, followed by the counit.

## Use

For the Artin–Schreier covering `u^q - u = t` of the projective line, totally ramified above
`∞` with Galois group `F_q`, suppose `ψ(c) - 1` is a unit for some `c`. The extension by zero
of `L_ψ` from the affine line is then a direct summand of the direct image of the constant sheaf
along the finite covering. That summand is the one described in Lemme (2.4.2) of N. Katz and G. Laumon,
*Transformation de Fourier et majoration de sommes exponentielles*, Publ. Math. IHÉS 62
(1985), used in their proof of the local acyclicity of the Fourier kernel at infinity. The
base change result moves such a description from a universal covering to any scheme mapping
to its base.

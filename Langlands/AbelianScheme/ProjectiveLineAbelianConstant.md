# Morphisms from the projective line to an abelian variety are constant: proof

`Langlands.AbelianScheme.projectiveLineAbelianConstant` proves
`Langlands.AbelianScheme.ProjectiveLineAbelianConstantStatement`. Let `K` be a
field, `B` an abelian scheme over `Spec K` and `f : ℙ¹_K ⟶ B` a morphism over
`K`. Then `f = (ℙ¹_K ⟶ Spec K) ≫ z` for a `K`-point `z` of `B`. The proof takes
`z = f([0 : 1])`.

J. S. Milne, *Abelian varieties* (registered as
`milne-abelian-varieties-1986-author-2022`), Corollary 3.8 (PDF p. 5), proves
this from the additive and the multiplicative group structures on open subsets
of `ℙ¹`. The proof here uses translations only. The morphism
`(x, s) ↦ f(x + s) - f(x)` on `ℙ¹_K ×_K 𝔸¹_K` vanishes on the fibre `s = 0`,
so by the rigidity lemma it depends only on `s`. It vanishes at `x = ∞`, which
every translation fixes, so `f(x + s) = f(x)` and `f` is constant on the affine
line. By density it is constant on `ℙ¹_K`.

The translation `Langlands.AbelianScheme.ProjectiveLineTranslation.translate`
of the module `Langlands.AbelianScheme.ProjectiveLineTranslation` is used over
the base `S = 𝔸¹_K = 𝔸(PUnit; Spec K)`, for the coordinate `s` of `𝔸¹_K`. It is
the morphism `τ : ℙ¹_S ⟶ ℙ¹_S`, `[x : y] ↦ [x + s y : y]`. Write
`π : ℙ¹_S ⟶ ℙ¹_K` for the base change projection, which is
`ProjectiveSpace.map` of the structure morphism `S ⟶ Spec K`.

## Auxiliary results

- `Langlands.AbelianScheme.geometricallyReduced_projectiveLine` (instance):
  `ℙ¹_K ⟶ Spec K` is geometrically reduced. For a field extension `L` of `K`
  the base change of `ℙ¹_K` to `L` is `ℙ¹_L` (`ProjectiveSpace.isPullback_map`),
  which is integral by the package instance `ProjectiveLine.isIntegral`, hence
  reduced.

- `Langlands.AbelianScheme.ProjectiveLineTranslation.map_zeroSection_translate_map`:
  let `φ : Spec K ⟶ 𝔸¹_K` be the zero section. The composite
  `ℙ¹_K ⟶ ℙ¹_S ⟶ ℙ¹_S ⟶ ℙ¹_K` of the inclusion of the fibre over `0`
  (`ProjectiveSpace.map` of `φ`), `τ` and `π` is the identity. Two morphisms
  out of `ℙ¹_K` that agree on both charts are equal
  (`Langlands.AbelianScheme.projectiveLine_hom_ext`). On the affine chart the
  composite is `[t : 1] ↦ [t + φ^* s : 1] = [t : 1]`, since the coordinate
  vanishes on the zero section (`AffineSpace.zeroSection_appTop_coord`). On the
  chart at infinity it is `[1 : z] ↦ [1 + (φ^* s) z : z] = [1 : z]`.

- `Langlands.AbelianScheme.ProjectiveLineTranslation.translate_map_comp_eq`
  (translation invariance): `τ ≫ π ≫ f = π ≫ f`.

## Proof of translation invariance

Work in `Over (Spec K)`, where `B.X` is a group object, so morphisms into it
form a group. Let `W` be `ℙ¹_S` over `K`, and let `τ ≫ π, π : W ⟶ ℙ¹_K` and
`f : ℙ¹_K ⟶ B.X` be the corresponding morphisms over `K`. Define
`G = (τ ≫ π ≫ f) / (π ≫ f) : W ⟶ B.X`, the quotient in this group.

1. If `a : V ⟶ W` satisfies `a ≫ τ ≫ π = a ≫ π`, then `a ≫ G = 1`, as
   precomposition is a group homomorphism (`GrpObj.comp_div`).
   `map_zeroSection_translate_map` gives this for the fibre inclusion
   `ℙ¹_K ⟶ W` over `0`. `infinity_translate` gives it for the section at
   infinity `∞ : 𝔸¹_K ⟶ W`.

2. The unit morphism `1 : V ⟶ B.X` factors through `Spec K`, so it is constant
   on points.

3. *Rigidity.* The square of `ProjectiveSpace.isPullback_map` identifies `W`
   with the fibre product `ℙ¹_K ×_K 𝔸¹_K`. The package rigidity lemma
   `AlgebraicGeometry.exists_eq_snd_comp` applies to `X = ℙ¹_K`, which is
   proper, geometrically connected and geometrically reduced over `K`. Here
   `Y = 𝔸¹_K` is connected, `Z = B` is separated over `K`, the morphism is `G`
   and the point is `y₀ = φ(pt)`. Its hypothesis is that `G` maps the fibre
   over `y₀` to a single point. Every point of that fibre comes from a point of
   `ℙ¹_K` through the fibre inclusion (`Scheme.Pullback.exists_preimage_pullback`
   for the base change square along `φ`). There `G` is the unit by step 1,
   which is constant by step 2. So `G = pr₂ ≫ h` for some `h : 𝔸¹_K ⟶ B`.

4. Composing with the section at infinity, which is a section of
   `pr₂ : ℙ¹_S ⟶ S` (`ProjectiveLine.infinity_over`), gives `h = ∞ ≫ G = 1`
   by step 1. Hence `G = pr₂ ≫ 1 = 1` (`MonObj.comp_one`), that is
   `τ ≫ π ≫ f = π ≫ f` (`div_eq_one`).

## Proof of the main theorem

Let `σ = [0 : 1] : S ⟶ ℙ¹_S` and let `z₀ = [0 : 1] : Spec K ⟶ ℙ¹_K`.

1. `σ ≫ τ ≫ π = affineChart K`. By
   `homOfSections_pairSections_one_translate`, `σ ≫ τ` is the point
   `[0 + s : 1] = [s : 1]` of `ℙ¹_S` over `𝟙 S`. Composing with `π` replaces
   the structure morphism by `S ⟶ Spec K` (`ProjectiveSpace.homOfSections_map`).
   The result is `[t : 1]` over `𝔸¹_K ⟶ Spec K`, which is the affine chart
   (`ProjectiveLine.affineChart_eq_homOfSections`).

2. `σ ≫ π = (S ⟶ Spec K) ≫ z₀`, by `ProjectiveSpace.homOfSections_map` and
   `ProjectiveSpace.comp_homOfSections`.

3. Hence `affineChart ≫ f = σ ≫ τ ≫ π ≫ f = σ ≫ π ≫ f = (S ⟶ Spec K) ≫ z₀ ≫ f`
   by translation invariance. The right side is
   `affineChart ≫ (ℙ¹_K ⟶ Spec K) ≫ z₀ ≫ f` (`ProjectiveLine.affineChart_over`).

4. The affine chart is an open immersion with nonempty source into the
   irreducible space `ℙ¹_K`, so its range is dense and it is dominant. The
   scheme `ℙ¹_K` is reduced and `B` is separated over `K`. Both
   `f` and `(ℙ¹_K ⟶ Spec K) ≫ z₀ ≫ f` lie over `K`, because
   `z₀ ≫ (ℙ¹_K ⟶ Spec K) = 𝟙` (`ProjectiveSpace.homOfSections_over`).
   By `AlgebraicGeometry.ext_of_isDominant_of_isSeparated` they are equal, and
   `z = z₀ ≫ f` is the required `K`-point.

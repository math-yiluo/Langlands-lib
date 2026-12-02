# Translations of the projective line

The module `Langlands.AbelianScheme.ProjectiveLineTranslation` constructs, for
a scheme `S` and a global section `s ∈ Γ(S, ⊤)`, the translation of the
projective line

```text
translate s : ℙ¹_S ⟶ ℙ¹_S,   [x : y] ↦ [x + s y : y],
```

a morphism over `S` that fixes the point at infinity `[1 : 0]`. On the affine
chart it is the translation `t ↦ t + s` of `𝔸¹_S`. All declarations lie in the
namespace `Langlands.AbelianScheme.ProjectiveLineTranslation`. Morphisms to
`ℙ¹_S` are written with the package construction
`ProjectiveSpace.homOfSections g (pairSections a b) _`. Over a structure
morphism `g : X ⟶ S`, this is the `X`-point `[a : b]` of `ℙ¹_S` for global
sections `a, b` of `X` that generate the unit ideal.

## Declarations

- `span_range_pairSections_one_add_mul c z`: for global sections `c, z` of a
  scheme, `1 + c z` and `z` generate the unit ideal, since
  `1 = (1 + c z) - c · z`.

- `translateAffine s : 𝔸¹_S ⟶ ℙ¹_S` is the point `[t + s : 1]`, where `t` is the
  coordinate of `𝔸¹_S` and `s` is pulled back to `𝔸¹_S`.

- `translateInfinity s : 𝔸¹_S ⟶ ℙ¹_S` is the point `[1 + s z : z]`, where `z`
  is the coordinate of `𝔸¹_S` seen as the chart at infinity.

- `translateAffine_overlap s` is the compatibility of these two morphisms on
  the overlap of the charts. It is the hypothesis of
  `Langlands.AbelianScheme.exists_projectiveLine_glue`: on the basic open
  `D(t)`, `[t + s : 1]` equals `[1 + s t⁻¹ : t⁻¹]`. Proof: the second family of
  homogeneous coordinates is the first multiplied by the unit `t⁻¹`, and
  `ProjectiveSpace.homOfSections_eq_of_unit_mul` says that rescaling all
  homogeneous coordinates by a unit does not change the point.

- `translate s : ℙ¹_S ⟶ ℙ¹_S` is the morphism obtained by gluing
  `translateAffine s` and `translateInfinity s` with
  `Langlands.AbelianScheme.exists_projectiveLine_glue`. The lemmas
  `affineChart_translate` and `infinityChart_translate` record its restrictions
  to the two charts.

- `homOfSections_pairSections_one_translate s g a`: for `g : X ⟶ S` and
  `a ∈ Γ(X, ⊤)`, the point `[a : 1]` is sent to `[a + g^* s : 1]`. Proof: the
  point `[a : 1]` is the composite of the `X`-point `a` of `𝔸¹_S` with the
  affine chart (`ProjectiveLine.homOfVector_comp_affineChart`), so the claim
  follows from `affineChart_translate` and the naturality
  `ProjectiveSpace.comp_homOfSections` of `homOfSections` in the source.

- `homOfSections_one_pairSections_translate s g b`: in the same way, the point
  `[1 : b]` is sent to `[1 + (g^* s) b : b]`, using the chart at infinity.

- `translate_over s`: `translate s` is a morphism over `S`. Both restrictions
  to the charts lie over `S` (`ProjectiveSpace.homOfSections_over`), and
  `Langlands.AbelianScheme.projectiveLine_hom_ext` concludes.

- `infinity_translate s`: `translate s` fixes the point at infinity
  `ProjectiveLine.infinity S = [1 : 0]`. This is the case `b = 0` of
  `homOfSections_one_pairSections_translate`, as `[1 + s · 0 : 0] = [1 : 0]`.

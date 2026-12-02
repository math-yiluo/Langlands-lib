# Gluing morphisms out of the projective line along its two charts

The module `Langlands.AbelianScheme.ProjectiveLineChartGluing` describes
morphisms out of the projective line `ℙ¹_S = ProjectiveLine S` over a scheme
`S` (the projective space on two homogeneous coordinates of the
`weil-conjectures` package) through its two standard affine charts. These are
`ProjectiveLine.affineChart S : 𝔸¹_S ⟶ ℙ¹_S`, `t ↦ [t : 1]`, and
`ProjectiveLine.infinityChart S : 𝔸¹_S ⟶ ℙ¹_S`, `z ↦ [1 : z]`, both open
immersions. Its declarations lie in the namespace `Langlands.AbelianScheme`.

## Declarations

- `projectiveLineChartCover S` is the open cover of `ℙ¹_S` indexed by `Bool`:
  the index `true` is the affine chart and `false` the chart at infinity. That
  the two charts cover `ℙ¹_S` is the package lemma
  `ProjectiveLine.opensRange_affineChart_sup_opensRange_infinityChart`.

- `projectiveLine_hom_ext S`: two morphisms `F G : ℙ¹_S ⟶ W` with
  `affineChart S ≫ F = affineChart S ≫ G` and
  `infinityChart S ≫ F = infinityChart S ≫ G` are equal. This is the
  extensionality of morphisms out of an open cover, applied to
  `projectiveLineChartCover S`.

- `exists_projectiveLine_glue S f₀ fI h`: let `f₀ fI : 𝔸¹_S ⟶ W` be morphisms
  and `t` the coordinate of `𝔸¹_S`. Suppose that `f₀` restricted to the basic
  open `D(t) ⊆ 𝔸¹_S` equals the composite of `fI` with the morphism
  `D(t) ⟶ 𝔸¹_S`, `t ↦ t⁻¹` (written with `AffineSpace.homOfVector` and the
  unit `t` of `Γ(D(t), ⊤)`). Then there is `F : ℙ¹_S ⟶ W` with
  `affineChart S ≫ F = f₀` and `infinityChart S ≫ F = fI`.

## Proof of the gluing lemma

The morphism `F` is `glueMorphisms` of the cover `projectiveLineChartCover S`
applied to `f₀` on the index `true` and `fI` on the index `false`. The
compatibility on the four pairwise intersections has to be checked. For a
chart with itself, both projections of the pullback of a monomorphism along
itself agree (`fst_eq_snd_of_mono_eq`). For the two mixed intersections, the
package lemma `ProjectiveLine.isPullback_affineChart_infinityChart` identifies
the pullback of the two charts with `D(t)`. Its two maps to `𝔸¹_S` are the
inclusion into the affine chart and `t ↦ t⁻¹` into the chart at infinity,
because `[t : 1] = [1 : t⁻¹]`. The compatibility is then the hypothesis `h`,
after composing with the isomorphism `isoPullback` of this pullback square
(or of its flip).

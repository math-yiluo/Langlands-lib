# Positive root vectors of points of the fixed apartment

The module `Langlands.Endoscopy.Weighted.FacetChamberSigns` describes the faces and chambers of
the root vectors of a transport `t : Transport R k` in its fixed apartment `t.flat e ∅` (from
`Langlands.Endoscopy.Weighted.FacetHeight` and `Langlands.Endoscopy.Weighted.FacetWeightSplit`)
by the signs of the roots at a point. Here `e : V ≃ₗ[ℝ] RealCocharacters D` identifies a real
inner product space `V` with the real cocharacters, `t.rootVector e a` is the vector of the fixed
apartment dual to the restriction of the root `a` to it, and `t.rootVectors e Q` is the finite set
of the nonzero root vectors of the roots in `Q`. For a point `μ` of the fixed apartment,
`posSet (t.rootVectors e R) μ` is the set of root vectors with positive inner product with `μ`:
the face of `μ`, a chamber when `μ` is regular.

These are elementary facts about a finite set of vectors stable under negation, the familiar
description of the faces of a root arrangement by sign vectors (Bourbaki, *Groupes et algèbres de
Lie*, Chapter V, §1). The module records them in terms of the roots `a ∈ R` rather than of the
root vectors, and specialises them to the point of an integral pairing of the characters, which
is how a cocharacter in a chart's apartment gives a point of the fixed apartment
(`Langlands.Endoscopy.Weighted.FacetChartDirection`).

## Results

In namespace `Langlands.Endoscopy.Weighted.Facet.Transport`:

- `rootVector_neg`: if `root b = -root a`, then `t.rootVector e b = -t.rootVector e a`.
- `posSet_rootVectors`: the root vectors of `Q` positive at `μ` are the root vectors of the roots
  `a ∈ Q` with `0 < ⟪t.rootVector e a, μ⟫`.
- `mem_inside_iff`: `μ` lies in the central flat `t.inside e S` exactly when every root vector of
  `S` is orthogonal to `μ`.
- `isRegular_of_inner_eq_zero`, `posSet_mem_parabolics`: a point `μ` of `t.inside e S` at which
  only roots of `S` have orthogonal root vectors is regular, so its positive root vectors form a
  chamber, an element of `parabolics (t.rootVectors e R) (t.inside e S)`.
- `posSet_mem_faces`: for every point `μ` of `t.inside e S` the positive root vectors form an
  element of `faces (t.rootVectors e R) (t.inside e S)`.
- `leviRoots_posSet`: if every root of `R` has its negative in `R` (as a root of the datum), the
  Levi root vectors `leviRoots` of the face of `μ` are the root vectors of the roots of `R`
  orthogonal to `μ`.
- `posSet_subset_iff`: under the same hypothesis, the positive root vectors of `μ'` lie among
  those of `μ` exactly when every root of `R` with `0 ≤ ⟪t.rootVector e a, μ⟫` also has
  `0 ≤ ⟪t.rootVector e a, μ'⟫`.
- `flatDirection hw`: for an integral pairing `w : D.X →ₗ[ℤ] ℤ` whose real cocharacter
  `realDirection w` corresponds to a point of the fixed apartment (proof `hw`), that point.
  `inner_flatDirection` states that its inner product with `t.rootVector e a` is
  `w (root a)`.
- `posSet_flatDirection`, `leviRoots_posSet_flatDirection`, `posSet_flatDirection_subset_iff`:
  the three descriptions above at the point of an integral pairing, with the inner products
  replaced by the values of the pairing on the roots.

## Proofs

`rootVector_neg` compares inner products with an arbitrary vector by `Transport.inner_rootVector`.
`posSet_rootVectors` and `mem_inside_iff` unfold membership in `posSet`, `rootVectors` and the flat
of `S`. For `isRegular_of_inner_eq_zero`, a root vector orthogonal to `μ` has its root in `S` by
hypothesis, so by `mem_inside_iff` its restriction to `t.inside e S` is zero; hence every root
vector with nonzero restriction there has nonzero inner product with `μ`. `leviRoots_posSet` uses that a root vector `α` lies outside the face of `μ` together
with `-α` exactly when `⟪α, μ⟫ = 0`, and that the root vectors are stable under negation by
`rootVector_neg`. For `posSet_subset_iff`, if `⟪t.rootVector e a, μ⟫ ≥ 0` but
`⟪t.rootVector e a, μ'⟫ < 0`, the root vector of the opposite root `b` is positive at `μ'` but not
at `μ`; conversely, a root vector positive at `μ'` that is not positive at `μ` gives an opposite
root nonnegative at `μ` and negative at `μ'`. The statements about `flatDirection` follow by
rewriting with `inner_flatDirection`, which is `inner_rootVector_realDirection` of
`Langlands.Endoscopy.Weighted.FacetChartDirection`.

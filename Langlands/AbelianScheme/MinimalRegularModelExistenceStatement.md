# Existence of minimal regular models of curves over a discrete valuation ring

`Langlands.AbelianScheme.MinimalRegularModelExistenceStatement` is the
existence of minimal models of curves over a discrete valuation ring (Stacks
Project, *Semistable Reduction*, Proposition 8.6). The module states the
proposition and does not prove it.

## Statement

For every universe `u`, every discrete valuation ring `R : Type u`
(`IsDomain R`, `IsDiscreteValuationRing R`) with fraction field `K : Type u`
(`IsFractionRing R K`), every scheme `C : Scheme.{u}` and every morphism
`c : C ⟶ Spec K` with `IsSmoothProperCurve c` (from
`Langlands/AbelianScheme/CurveAlbanese.lean`: `c` is smooth of relative
dimension one, proper and geometrically connected), there are a scheme
`X : Scheme.{u}` and morphisms `x : X ⟶ Spec R`, `i : C ⟶ X` with
`IsMinimalRegularModel c x i` (from
`Langlands/AbelianScheme/MinimalRegularModel.lean`). That is:

- `X` is regular, `x` is proper and flat, and `i` identifies `C` with the
  generic fibre: the square formed by `i`, `c`, `x` and
  `Spec.algebraMap R K : Spec K ⟶ Spec R` is a pullback;
- every morphism `f : X ⟶ Y` to another such regular proper model
  `(Y, y, j)` of `C` with `f ≫ y = x` and `i ≫ f = j` is an isomorphism.

## Relation to the sources

Source: the Stacks Project, version ed88ff78, chapter *Semistable Reduction*
(tag 0C2P), registered as `stacks-project-ed88ff78-semistable-reduction`
(printed page numbers equal PDF page numbers), Proposition 8.6 (tag 0C2W,
printed p. 35): a smooth projective curve `C` over `K` with
`H⁰(C, 𝒪_C) = K` has a minimal model, that is a regular proper model without
exceptional curves of the first kind (Definition 8.4, tag 0C2V, printed
p. 34).

The Stacks Project's proof runs as follows. The scheme theoretic image `X` of
`C` in some `P^n_R` is a projective model of `C` (Lemma 8.1, tag 0C2S,
printed p. 33). It has a resolution of singularities `X' → X`, and `X'` is a
model of `C` (Lemma 8.3, tag 0C2U, printed p. 34). This uses Lipman's theorem
(chapter *Resolution of Surfaces*, tag 0ADW, registered as
`stacks-project-ed88ff78-resolution-of-surfaces`, Theorem 14.5, tag 0BGP,
printed p. 42) in the form of its condition (4), which Lemmas 8.2 and 8.3
(tags 0C2T and 0C2U) verify over an arbitrary discrete valuation ring with no
excellence hypothesis. Then `X'` is a regular proper model, and contracting
exceptional curves of the first kind one at a time (Lemma 8.5, tag 0CD9,
printed pp. 34–35) ends with a minimal model.

The Lean statement is Proposition 8.6:

- Hypotheses. `IsSmoothProperCurve c` gives a smooth projective curve with
  `H⁰(C, 𝒪_C) = K`: a smooth proper curve over a field is projective, and
  `H⁰(C, 𝒪_C) = K` because `C` is proper, geometrically reduced and
  geometrically connected over `K`.
- Conclusion. A minimal model in the sense of Definition 8.4 satisfies
  `IsMinimalRegularModel`. The Markdown of
  `Langlands/AbelianScheme/MinimalRegularModel.lean` proves this from the
  factorization of proper birational morphisms of regular surfaces into
  blowups in closed points (*Resolution of Surfaces*, Lemma 17.1, tag 0C5R,
  printed p. 52): a morphism of regular proper models out of `X` that is not
  an isomorphism would make the exceptional fibre of its last blowup an
  exceptional curve of the first kind in `X`.

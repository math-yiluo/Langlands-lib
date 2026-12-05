# Fibres of elementary fibrations on complex points

Let `f : X ⟶ S` be a morphism of schemes over `ℂ` (objects of `Over (Spec ℂ)`) and `s` a
complex point of `S`. The fibre of the continuous map `f(ℂ) : X(ℂ) → S(ℂ)` over `s` is the
space of complex points of the scheme-theoretic fibre `X ×_S Spec ℂ`. When `f` has relative
curve compactification data (`HasRelativeCurveCompactification`, module
`ElementaryFibration`), so does that fibre over `Spec ℂ`. This module proves both facts. It
transports `PuncturedCurveCohomologyStatement` (module `ElementaryFibrationTopology`) to any
space homeomorphic to a fibre of `f(ℂ)`, with coefficients in locally constant functions.

## Results

- `HasRelativeCurveCompactification.of_iso_comp`: the compactification data of `f : X ⟶ S`
  give compactification data of `e.hom ≫ f` for an isomorphism `e : X' ≅ X`. The open immersion
  is precomposed with `e.hom`, and its image does not change.
- `ringTest_hom_complex` and `subsingleton_ringPoint_ringTest`: the test object `Spec ℂ` over
  `Spec ℂ` has the identity as structure morphism, so it has exactly one complex point.
- `pointHom s` is the complex point `s` as a morphism `Spec ℂ ⟶ S` over `Spec ℂ`, and
  `pointFibre f s` is the pullback of `f` along it, a scheme over `Spec ℂ`.
- `pointFibreHomeomorph`: the complex points of `pointFibre f s` are homeomorphic to the
  preimage of `{s}` under `f(ℂ)`. The complex-point functor sends the pullback square to a
  pullback of spaces (`schemePullbackPointHomeomorph` in `SchemePointFiniteLimits`). The map
  from the one-point space `(Spec ℂ)(ℂ)` to `S(ℂ)` is an embedding with image `{s}`, and
  `TopCat.pullbackHomeoPreimage` identifies that pullback with the preimage of the image.
- `pointFibre_hom`: the structure morphism of `pointFibre f s` is, up to the canonical
  isomorphism of pullbacks under `Over.forget`, the base change of `f.left` along the point.
- `hasRelativeCurveCompactification_pointFibre`: if `f.left` has relative curve
  compactification data, so does the structure morphism of `pointFibre f s`, by
  `HasRelativeCurveCompactification.baseChange` and `of_iso_comp`.
- `locallyOfFiniteType_pointFibre`: if `X` is locally of finite type over `ℂ`, so is
  `pointFibre f s`. Here `f.left` is locally of finite type because `f.left ≫ S.hom = X.hom`
  is, and the fibre is its base change.
- `fibre_lcCohomology`: assume `PuncturedCurveCohomologyStatement`, that `X` is locally of
  finite type over `ℂ` and that `f.left` has relative curve compactification data. Let `F` be a
  space homeomorphic to the fibre of `f(ℂ)` over `s`, and `M` a module with finite underlying
  set over a commutative ring `R`. Then the cohomology of `F` with coefficients in locally
  constant `M`-valued functions (`LocallyConstantCohomology.lcCohomology`) vanishes in degrees
  at least two and is finite in degrees zero and one. The statement applied to
  `pointFibre f s` gives this for the constant sheaf on its complex points. The constant sheaf
  is the sheaf of locally constant functions (`OpenRestriction.constantSheafIso`), and pullback
  along the homeomorphism `F ≅ (pointFibre f s)(ℂ)` is an isomorphism on cohomology
  (`isIso_lcPullback_of_isIso`).

# Automorphic forms with classes in a closed invariant subspace of `L²` of `GL_n`

Module `Langlands.Automorphic.GeneralLinearClosedSubspaceForms`, namespace
`Langlands.Automorphic.GroupSchemeFunctions`. It extends the construction of
[`GeneralLinearSummandFormsNonzero`](GeneralLinearSummandFormsNonzero.md) from cuspidal
summands to every closed invariant subspace of `L²` that is minimal. No cuspidality is
assumed.

## Setting

`F` is a number field and `GL_{r+1}` is the general linear group scheme over `F`. `T` is a
split torus with a central homomorphism `i : T → GL_{r+1}`. Its character restriction is
injective with image of finite index. `μQ` is the Haar measure on the positive-central rational
quotient, and `ρ` is the bounded right action of the adelic points on `L²(μQ)`. `A` is a
submodule of `L²(μQ)`. Where stated, `A` is closed and `ρ`-invariant. "Minimal" means that
every closed `ρ`-invariant submodule of `A` is `0` or `A`.

## Definitions

- `closedSubspaceForms F r T i A`: the stable automorphic functions on `GL_{r+1}(𝔸_F)` whose
  matrix-model continuous function has an `L²` class (`IsGeneralLinearFormClass`) in `A`.
  `mem_closedSubspaceForms` unfolds membership.
- `closedSubspaceRealization F r T i hi I e hc A hAc hAinv`: the same submodule as an
  `OperatorRealization F (r+1)`, for closed invariant `A`.
  `closedSubspaceRealization_toContinuous` identifies its continuous model with
  `stableToContinuous`.
- `closedSubspaceClassMap`: the linear map from that realization to `L²(μQ)` sending a form to
  its class. It is linear because classes are unique (`IsGeneralLinearFormClass.unique`).

## Results

- `exists_ideal_smoothedClass_eq_zero_of_closed`: for nonzero minimal closed invariant `A`,
  some ideal of finite codimension in the centre of the archimedean enveloping algebra kills
  every archimedean smoothing `smoothedClass` of every vector of `A`. The vector must have a
  continuous representative invariant under an open subgroup of the finite adelic matrices. The
  proof combines `ArchimedeanGL.exists_ideal_smoothingFamily_eq_zero`, the unitary Schur argument
  for minimal subspaces, with `smoothedClass_family_eq_zero`.
- `closedSubspaceForms_ne_bot_of_regular`: for nonzero minimal closed invariant `A`, a regular
  vector of `A` (`IsRegularVector`) that is also `K∞`-finite gives a nonzero form with class in
  `A`. The steps are those of `summandForms_ne_bot_of_regular` in
  [`GeneralLinearSummandFormsNonzero`](GeneralLinearSummandFormsNonzero.md), with the
  cuspidality step left out and the centre ideal taken from the previous result.
  1. `exists_smoothedClass_ne_zero` gives a kernel `κ`, invariant under conjugation by `K∞`,
     with nonzero smoothed class. `exists_finiteSmooth_smoothing` gives a finite-smooth function
     `f` with that class. The class lies in `A` by `smoothedClass_mem`.
  2. `f` is an automorphic form by `isAutomorphicForm_iff_source_conditions`. Its finite level
     comes from its finite-smooth carrier. Its `K∞`-finiteness comes from
     `isFiniteVector_smoothedClass` and `isInfiniteFinite_of_isGeneralLinearFormClass`. The centre
     ideal kills it by `centerAction_slice_eq_zero`. Its polynomial growth on each finite slice
     comes from `quotientMassBound_weightedQuotientOrbitIntegral` and
     `QuotientMassBound.sliceGrowth`.
  3. `automorphicOperatorCore_eq` makes `f` a stable automorphic function. If the forms were
     `⊥`, `f` and hence its nonzero class would vanish.
- `closedSubspaceForms_ne_bot`: every nonzero minimal closed invariant `A` contains the class
  of a nonzero stable automorphic function. Three results turn a nonzero vector of `A` into the
  vector needed above: `exists_isRegularVector_convolution` (with the continuous-representative
  theorem `groupSchemeQuotientL2ContinuousRepresentative`), `exists_isRegularVector_level` and
  `exists_isRegularVector_compactFinite`. The Borel Haar measure on the archimedean group is
  right invariant under `K∞` by `map_mul_right_eq_self_of_isCompact`.
- `closedSubspaceForms_rightTranslate`: if a right translate of a form with class in an
  invariant `A` is a stable automorphic function, its class is the translated class, which lies
  in `A` (`IsGeneralLinearFormClass.rightTranslate`).
- `closedSubspaceForms_operator_invariant`: for closed invariant `A`, the forms are stable
  under the concrete operator algebra. By `operator_invariant_iff` it is enough to check finite
  adelic translation, translation by `K∞` and the enveloping action. The first two follow from
  the previous result. The third is `generalLinearClosedFormClassesEnveloping` of
  [the enveloping module](GeneralLinearSummandFormsEnveloping.md).
- `exists_closedSubspaceClass`, `closedSubspaceClassMap_isClass`, `closedSubspaceClassMap_mem`:
  every form of the realization has a class in `A`, and the class map picks it.
- `closedSubspaceClassMap_injective`: a form is determined by its class
  (`generalLinearFormClass_form_eq`, then faithfulness of the continuous model).
- `closedSubspaceRealization_ne_bot`: the realization of a nonzero minimal closed invariant
  `A` is nonzero.
- `mem_fullAEL2CuspidalSubmodule_of_isCuspidal`: if a matrix-model continuous function is
  cuspidal (`Langlands.Automorphic.IsCuspidal`) and has an `L²` class, the class lies in the
  full almost-everywhere cuspidal subspace `fullAEL2CuspidalSubmodule`. This uses
  `mem_normalizedGeneralLinearParabolicCuspidal_iff` and `groupSchemeFullAEL2ContinuousCuspidality`.
  The module proves only this direction.

## Provenance

Getz and Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 6.6.4, printed
p. 172 (PDF p. 186): the `K`-finite vectors of a discrete automorphic representation form an
automorphic representation. The book derives smoothness from Proposition 4.4.7, `Z(𝔤)`-finiteness
from the infinitesimal character of an irreducible admissible `(𝔤, K∞)`-module (Corollary 4.6.3),
and moderate growth from Lemma 4.4.13. The retained source is
`getz-hahn-2024-automorphic-representations`.

The construction here is internal to the Library and differs from the book. It produces one
nonzero form by convolution, averaging and archimedean smoothing of a vector of `A`, as in
[`GeneralLinearSummandFormsNonzero`](GeneralLinearSummandFormsNonzero.md). Finiteness of the
centre action comes from the unitary Schur argument for a minimal closed invariant subspace, not
from admissibility. Moderate growth comes from the conjugate mass bound of
`GroupSchemeQuotientMassBound`. The module does not prove that the forms are dense in `A`.

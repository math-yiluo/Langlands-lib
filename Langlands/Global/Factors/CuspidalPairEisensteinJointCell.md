# The archimedean open cell at all infinite places

Module `Langlands.Global.Factors.CuspidalPairEisensteinJointCell`.

## Purpose

Let `F` be a number field, `F_∞` its ring of infinite adeles, and `r`, `t` natural numbers. The
archimedean block-swap integral `blockSwapArchimedeanIntegral r t S φ s g` (module
`GeneralLinearResidualBlockSwapArchimedeanReduction`) integrates over the `(t + 1) × (r + 1)`
matrices with entries in `F_∞`, for the Haar measure `archimedeanOpenCellHaar F r t`. The local
intertwining operators at the infinite places integrate over matrices with entries in the local
fields `placeField i`, one for each index `i : Index F` (`ℝ` at a real place, `ℂ` at a complex
place). This module identifies the two sides:

- a matrix over `F_∞` is the same as a family of local matrices, one at each indexed infinite
  place (`jointMatrix`);
- `archimedeanOpenCellHaar F r t` is a positive constant `jointCellFactor r t μ` times the image of
  the product of the entrywise Haar measures built from chosen additive Haar measures `μ i` on the
  local fields (`archimedeanOpenCellHaar_eq_smul_map`);
- the open-cell point `w u'(X) g` of an assembled matrix `X` has the components
  `w_i u'(X_i) g_i` at the infinite places (`openCell_jointMatrix`).

The setting is that of C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS (4) 22 (1989). In §II.1, pp. 643–644, global induction is described in the compact picture
and the global normalization factors are products of local factors. At the opening of §III.1,
pp. 649–650, the paragraph preceding Lemma III.1 expresses the normalized global intertwining
operator through the product of the normalized local operators at a chosen finite set of places.
For the infinite places this rests on the decomposition of `F_∞` as the product of the
completions at the infinite places and on the uniqueness of Haar measure up to a positive
constant, which this module states for the open cell of the interchange of two blocks. The
statements are derived: the paper uses these identifications without writing them out.

## Contents

### Measurable structure of the local fields

These four declarations are global instances on `placeField i`, defined by cases on the index:
at a real index they are the instances of `ℝ`, at a complex index those of `ℂ`.

- `placeFieldMeasurableSpace i`, `placeFieldBorelSpace i`: the Borel σ-algebra on
  `placeField i`.
- `placeFieldSecondCountable i`: `placeField i` is second countable.
- `placeFieldSigmaFinite i μ`: an additive Haar measure `μ` on `placeField i` is σ-finite.

### Adelic elements through their components at the indexed places

- `ext_placeModel`: two elements of `AdelicGL F n` with the same finite part
  (`AdelicGL.finite`) and the same components `(placeModel i).component` at all indexed infinite
  places are equal. *Proof.* Every infinite place `v` is real or complex, hence the place of the
  index `.inl ⟨v, _⟩` or `.inr ⟨v, _⟩`; at that place the component determines the completion
  component, because the ring equivalence of the place model is injective; then
  `ext_components` applies.
- `component_ofFinite i x`: an element `AdelicGL.ofFinite F n x` with identity infinite part has
  component `1` at every indexed place.
- `jointInclusion_components_mul_ofFinite g`: every `g` is
  `jointInclusion n (fun i => (placeModel i).component g) * AdelicGL.ofFinite F n (AdelicGL.finite F n g)`,
  that is, `g = ι_∞((g_i)_i) · g_fin` with `g_i` the component of `g` at `i`.

### Archimedean matrices at the indexed places

- `placeCoordinate i x` and `ofPlaceCoordinates x`: the coordinate of an infinite adele `x` at the
  indexed place `i`, and the infinite adele with prescribed coordinates, both through the ring
  isomorphism `InfiniteAdeleRing.ringEquiv_mixedSpace F` of `F_∞` with the mixed space (the
  product of `ℝ` over the real places and `ℂ` over the complex places). The two maps are inverse
  to each other (`placeCoordinate_ofPlaceCoordinates`, `ofPlaceCoordinates_placeCoordinate`) and
  continuous (`continuous_placeCoordinate`, `continuous_ofPlaceCoordinates`).
  `ringEquiv_ofPlaceCoordinates x i`: the component of `ofPlaceCoordinates x` at the place
  `(placeModel i).place`, read through the ring equivalence of the place model, is `x i`; so the
  coordinates agree with the place models `placeModel i` used by the joint inclusion.
- `jointMatrix r t`: the continuous additive equivalence (`≃ₜ+`) from families
  `X = (X_i)_i` of `(t + 1) × (r + 1)` matrices over the `placeField i` to
  `(t + 1) × (r + 1)` matrices over `F_∞`, given entrywise by `ofPlaceCoordinates`
  (`jointMatrix_apply`).
- `component_openCellUnipotent_jointMatrix X i`: the component at `i` of the global open-cell
  unipotent element `openCellUnipotent F r t (archimedeanMatrix F r t (jointMatrix r t X))` is the
  local element `LocalJacquet.openCellUnipotent (placeField i) r t (X i)`.
- `openCell_jointMatrix X g`: with `w = openCellWeyl F r t` and
  `w_i = LocalJacquet.openCellWeyl (placeField i) r t`,
  `w u'(jointMatrix X) g = ι_∞((w_i u'(X_i) g_i)_i) · AdelicGL.ofFinite (AdelicGL.finite (w g))`.
  *Proof.* Write the left side through its components and finite part
  (`jointInclusion_components_mul_ofFinite`); the components are computed by the previous item
  and by the component of `w` at `i` (`component_openCellWeyl` of the module
  `CuspidalPairEisensteinArchimedeanBridge`), and the archimedean unipotent element has identity
  finite part (`ArchimedeanJacquet.finite_openCellUnipotent_archimedeanMatrix`).

### Haar measures

Inside the module the matrices over `F_∞` carry the Borel σ-algebra, for which
`archimedeanOpenCellHaar F r t` is defined; these instances are local to the module.

- `jointCellMeasure r t μ`: for additive Haar measures `μ i` on the local fields, the product
  `Measure.pi fun i => rectangularMeasure (μ i) (t + 1) (r + 1)` over the indexed places of the
  entrywise product measures on the local matrices.
- `jointMatrixMeasurableEquiv r t`: `jointMatrix r t` as a measurable equivalence (for the Borel
  σ-algebras, from the underlying homeomorphism).
- `jointCellFactor r t μ : ℝ≥0`: the Haar scalar factor
  `Measure.addHaarScalarFactor (archimedeanOpenCellHaar F r t) ((jointCellMeasure r t μ).map (jointMatrixMeasurableEquiv r t))`.
  It depends only on the measures. `jointCellFactor_pos`: it is positive.
- `archimedeanOpenCellHaar_eq_smul_map μ`:
  `archimedeanOpenCellHaar F r t = jointCellFactor r t μ • (jointCellMeasure r t μ).map (jointMatrixMeasurableEquiv r t)`.
  *Proof.* The image of the additive Haar measure `jointCellMeasure r t μ` under the continuous
  additive equivalence `jointMatrix r t` is an additive Haar measure
  (`ContinuousAddEquiv.isAddHaarMeasure_map`); two additive Haar measures on the locally compact,
  second countable group of matrices over `F_∞` differ by their scalar factor
  (`Measure.isAddLeftInvariant_eq_smul`).
- `integral_archimedeanOpenCellHaar μ G`: the change of variables
  `∫ G(x) d(archimedeanOpenCellHaar F r t)(x) = jointCellFactor r t μ • ∫ G(jointMatrix r t X) d(jointCellMeasure r t μ)(X)`
  for every `G` with values in `ℂ`.
- `integrable_comp_jointMatrix μ hG`: if `G` is integrable for `archimedeanOpenCellHaar F r t`,
  then `X ↦ G (jointMatrix r t X)` is integrable for `jointCellMeasure r t μ`.
- `ae_jointMatrix μ hp`: a property holding almost everywhere for `archimedeanOpenCellHaar F r t`
  holds at `jointMatrix r t X` for almost every `X` for `jointCellMeasure r t μ`.

The last two follow from `archimedeanOpenCellHaar_eq_smul_map`, since the factor is positive and
finite and `jointMatrixMeasurableEquiv r t` is a measurable embedding.

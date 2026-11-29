# Matched auxiliary tests at a split place

Module `Langlands.BaseChange.SplitPlaceAuxiliaryTests`, namespace `Langlands.BaseChange`. It
states `SplitPlaceAuxiliaryTestsStatement.{u, v, uW}` and proves it as
`splitPlaceAuxiliaryTests`. It also proves the transport lemmas listed below.

## Statement

Let `K : Type u` and `L : Type v` be number fields with `L` over `K`, the adele quotient of `L`
compact, `σ : L ≃ₐ[K] L` and `p` a finite place of `K` at which `L/K` is cyclic-shift split of
degree `m + 1` (`TraceFormula.IsCyclicShiftSplit K L K_p σ (m + 1)`). Let `T` be a cuspidal
operator realization of `GL_{r+1}` over `L` whose class is `σ`-stable and `P` a spectral
presentation of `T` whose local components at all places above `p` are supercuspidal
(`LocalRealization.IsSupercuspidal`). Give `K_p ⊗_K L` its module topology over `K_p` and the
groups `GL_{r+1}(K_p)`, `GL_{r+1}(K_p ⊗_K L)` and `GL_{r+1}(K_p^{m+1})` their Borel
σ-algebras. Then there are

* an enumeration `ι : Fin (m + 1) ≃ FinitePlacesAbove L p` and an isomorphism of
  `K_p`-algebras `Θ : K_p ⊗_K L ≃ K_p^{m+1}` whose `i`-th coordinate is the `ι i`-component of
  `finiteTensorMap p` read through the completed inclusion `K_p → L_{ι i}`, and which carries
  `id ⊗ σ` to the cyclic shift `splitCyclicShift K_p (m + 1)`;
* equivalences between all coordinate components `splitCoordinateComponent p P ι i`, the local
  components at `ι i` read on `GL_{r+1}(K_p)`,

such that, for the first place `w₀ = ι 0` and `π = splitPlaceComponent p P w₀` (the local
component of `P` at `w₀`, read on `GL_{r+1}(K_p)` through the completed inclusion), `π` is
supercuspidal (`GeneralLinear.IsSupercuspidal`) and irreducible, and for every admissibility
proof of `π`, every Haar measure `μF` on `GL_{r+1}(K_p)` and every Haar measure `μE` on
`GL_{r+1}(K_p ⊗_K L)` such that the pushforward of `μE` by `Θ` is a split product Haar measure
for `μF` (`IsSplitProductHaar`):

1. there is a matched array `(f, ψ, ψw, φ)` (`IsSplitPlaceMatchedArray`, below) such that `f`
   and `ψw w₀` have vanishing constant terms (`HasVanishingConstantTerms`) and
   `tr π(f) = 1` (`Character.distribution` for `μF`);
2. if `TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, v}` holds, there is a matched
   array `(f, ψ, ψw, φ)` such that `f` is supported in the regular elliptic set
   (`IsEllipticSupported`), `φ` is supported in the `id ⊗ σ`-elliptic set
   (`IsSigmaEllipticSupported`) and `tr π(f) ≠ 0`.

The first place enters the statement as a variable `w₀` with the hypothesis `w₀ = ι 0`.

**Matched arrays.** `IsSplitPlaceMatchedArray p σ ι Θ μF μE f ψ ψw φ` says, for a lower test
`f` on `GL_n(K_p)`, split factors `ψ i` on `GL_n(K_p)`, tests `ψw w` on `GL_n(L_w)` for the
places `w` above `p` and an upper test `φ` on `GL_n(K_p ⊗_K L)`, all Schwartz–Bruhat:

* `ψ 0 = f` and the ordered convolution `convolutionProduct μF ψ` is `f`;
* `ψw (ι i)` read through the completed inclusion is `ψ i`:
  `ψw (ι i) (g) = ψ i g` for `g ∈ GL_n(K_p)` viewed in `GL_n(L_{ι i})`;
* `φ g` is the product over the places `w` above `p` of `ψw w (g_w)`, where `g_w` is the image
  of `g` under the `w`-component of `finiteTensorMap p`;
* `φ g = splitTensor ψ (Θ g)`, the split tensor of the `ψ i` in the coordinates `Θ`;
* `φ` and `f` are concordant for `id ⊗ σ` of order `m + 1` and the measures `μF`, `μE`
  (`AreConcordant`).

At a place where `E/F` splits, `G(E_v) = G(F_v)^l`, `σ` acts by the cyclic shift, and a tensor
test `φ_1 ⊗ ⋯ ⊗ φ_l` on `G(E_v)` matches the convolution `φ_1 * ⋯ * φ_l` on `G(F_v)`
(Arthur–Clozel 1989, Chapter 1, §5, (5.1)–(5.2), printed pp. 48–49; Henniart–Lemaire 2011,
II.2.15). The matched arrays are such tests at the auxiliary split places of the comparison of
trace formulas in Arthur–Clozel (1989), Chapter 1, §6.3, printed pp. 56–57, where the cusp
is supercuspidal: the first array gives a cuspidal test, the second an elliptic one.

## Transport lemmas

* `isModuleTopology_completion`: `L_w` has the module topology over `K_p`.
* `completedInclusionEquiv p w hw`: a surjective completed inclusion `K_p → L_w` as a ring
  isomorphism; `continuous_completedInclusionEquiv` and
  `continuous_completedInclusionEquiv_symm` show it is a homeomorphism.
* `algebraMap_surjective_of_coordinates`: in completion coordinates every completed inclusion
  `K_p → L_w` with `w` above `p` is surjective.
* `HasVanishingConstantTerms.comp_fieldEquiv_symm`: vanishing constant terms are preserved by
  entrywise transport `GeneralLinear.fieldEquiv` along a homeomorphic field isomorphism.
* `completedInclusionTest p w hw ψ`: the test `ψ ∘ (entrywise completed inclusion)⁻¹` on
  `GL_n(L_w)`, with `completedInclusionTest_apply_map` and
  `hasVanishingConstantTerms_completedInclusionTest`.
* `splitTensor_comp_splitCoordinates`: a split tensor read through `Θ` is the product of the
  transported factors in the components of `finiteTensorMap p`.
* `continuous_splitCoordinates`, `continuous_splitCoordinates_symm`, `splitCoordinatesGLEquiv`
  (the matrix map of `Θ` as an isomorphism of topological groups) and
  `splitCoordinatesGLEquiv_apply`.
* `areConcordant_comp_splitCoordinates`: concordance for the cyclic shift on the split group,
  with the pushforward of `μE` by `Θ`, pulls back to concordance for `id ⊗ σ` with `μE`.
* `isSigmaEllipticSupported_comp_splitCoordinates`: σ-elliptic support pulls back likewise.
* `splitGroupedTest p Θ φ`: a test on the split group read through `Θ`, with
  `splitGroupedTest_apply`.
* `isSplitProductHaar_of_completionChart`: if the chart `g ↦ (g_w)_w` carries `μE` to the
  product of measures `ν w` and each completed inclusion carries `μF` to `ν w`, then the
  pushforward of `μE` by `Θ` is a split product Haar measure for `μF`.
* `map_normalizedCompactOpenHaar_localIntegral`: a surjective completed inclusion carries the
  Haar measure of mass one on `GL_n(O_p)` (`RankinSelberg.normalizedCompactOpenHaar` of
  `FiniteAdelicGL.localIntegral K n p`) to the one on `GL_n(O_w)`.
* `isSplitProductHaar_normalizedCompactOpenHaar`: if the chart carries `μE` to the product of
  the Haar measures of mass one on the `GL_n(O_w)`, the pushforward of `μE` by `Θ` is a split
  product Haar measure for the Haar measure of mass one on `GL_n(O_p)`.
* `isSplitPlaceMatchedArray_of_splitMatchedTensor`: a `SplitMatchedTensor` for `μF` and the
  pushforward of `μE` by `Θ` gives a matched array, with the cusp-form and elliptic support
  implications.
* `splitPlaceComponent`, `splitCoordinateComponent_eq_splitPlaceComponent` and
  `splitPlaceComponent_eq_comp_fieldEquiv`.

## Proof

**Completions.** `L_w` is a finite-dimensional vector space over the complete nontrivially
valued field `K_p`, so it has the module topology (`isModuleTopologyOfFiniteDimensional`). A
`K_p`-linear bijection out of `L_w` is then continuous, which gives the continuity of the
inverse of a surjective completed inclusion. Surjectivity in completion coordinates: for
`z ∈ L_{ι i}` choose `y ∈ K_p ⊗_K L` with `finiteTensorMap p y` equal to `z` at `ι i` and `0`
elsewhere (`completedTensorComparison`); then `z` is the image of the coordinate `Θ y i`.

**Vanishing constant terms.** The entrywise isomorphism `e = GeneralLinear.fieldEquiv` maps
each standard block unipotent subgroup onto the corresponding one
(`GeneralLinear.BlockShape.unipotentSubgroup_comap_fieldEquiv`), so it restricts to an
isomorphism of topological groups `U(L_w) ≃ U(K_p)`. A Haar measure on `U(L_w)` pushes forward
to a Haar measure on `U(K_p)`; integrability and the vanishing of
`∫_U f(e⁻¹x · u · e⁻¹y) du` transfer by `integrable_map_equiv` and `integral_map_equiv`.

**Concordance and elliptic support.** These are the Library's
`areConcordant_pullback_ringEquiv` and `generalLinearRingEquiv_isNormAssociated_iff` (module
`Langlands.BaseChange.ConcordanceRingEquiv`) for the identity of `K_p` and the ring
isomorphism `Θ`, which commutes with the scalars and carries `id ⊗ σ` to the shift.

**Split product Haar measures.** For split factors `ψ i`, the integral of `splitTensor ψ` for
the pushforward of `μE` by `Θ` is the integral over `μE` of `splitTensor ψ ∘ Θ`. By
`splitTensor_comp_splitCoordinates` this is the integral over the pushforward of `μE` by the
chart, the product measure of the `ν w`, of the product of the transported factors, hence the
product over `w` of the integrals (`integral_fintype_prod_eq_prod`). Reindexing by `ι` and
pulling each integral back to `μF` along the completed inclusion gives `∏ i ∫ ψ i dμF`. The
normalized case uses `RankinSelberg.FieldTransport.normalizedCompactOpenHaar_map`: the
completed inclusion maps `GL_n(O_p)` onto `GL_n(O_w)`, since an element of `K_p` is integral
exactly when its image in `L_w` is (`FiniteExtension.completionMap_mem_integers_iff`).

**Main statement.** `splitPlaceCompletionCoordinates` gives `ι` and `Θ`; the equivalences of
the coordinate components are `nonempty_localComponent_comp_algebraMap_equiv_of_split` (module
`Langlands.BaseChange.SplitPlaceStableComponents`). The supercuspidal local component at
`w₀` has an irreducible representation that is supercuspidal in the sense of
`GeneralLinear.IsSupercuspidal` (`LocalRealization.isSupercuspidal_iff_representation`);
both properties pass to `π` along the entrywise completed inclusion
(`GeneralLinear.isSupercuspidal_comp_fieldEquiv`, `isIrreducible_comp_continuousMulEquiv_iff`).
The pushforward of `μE` by `Θ` is a Haar measure. `splitSupercuspidalAuxiliaryTests` (module
`Langlands.BaseChange.SplitSupercuspidalAuxiliaryTests`) applied to `π` and these measures
gives split matched tensors with a cusp-form lower test of trace one and, under the elliptic
nonvanishing statement, with an elliptically supported lower test of nonzero trace.
`isSplitPlaceMatchedArray_of_splitMatchedTensor` turns them into matched arrays.

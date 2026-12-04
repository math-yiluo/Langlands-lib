# Matsushima's decomposition for the norm-one group from its analytic inputs

`Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaReduction` proves
`harrisUnitaryMatsushimaSpectrum_of_inputs`. The four statements of
`HarrisUnitaryMatsushimaInputs` imply `HarrisUnitaryMatsushimaSpectrumStatement n I d`, the
decomposition of the smooth relative cohomology of a compact quotient `Δ \ G¹` of the norm-one
group `G¹ = HarrisUnitaryGroup n I d` (module `HarrisUnitaryMatsushimaSpectrum`). The four
statements are:

- `HarrisUnitarySmoothProjectionStatement` (A): smooth spectral projections;
- `HarrisUnitaryHarishChandraStatement` (B): irreducibility and admissibility of the
  compact-finite constituents;
- `HarrisUnitarySmoothCohomologyFiniteStatement` (C1): finiteness of the smooth relative
  cohomology;
- `HarrisUnitarySmoothSeparationStatement` (C2): separation of coboundaries.

The file proves the implication. It does not prove A, B, C1 or C2.

The argument follows the proof of Theorem VII.3.2 in Borel–Wallach, *Continuous cohomology,
discrete subgroups, and representations of reductive groups*, 2nd ed. (2000), printed
pp. 143–144:

- take the discrete Hilbert decomposition of `L²(Δ \ G¹)` into irreducible closed invariant
  subspaces;
- use the finiteness of `H^*(Γ; E)` (3.2(6)) and the closedness of coboundaries (Lemma 3.3) to
  replace the Hilbert sum of coefficients by the algebraic direct sum;
- pass from the smooth vectors of each summand to its compact-finite vectors (I.2.2 and I.5.1).

The Lean proof differs from Borel–Wallach in one step. Borel–Wallach splits off a finite set of
summands and shows that the cohomology of the remaining summands vanishes. Here the projections
onto all summands detect every class: in degree `0` by Hilbert-sum completeness, in positive
degree by C2. The algebraic construction `cohomologyEquivDirectSumOfProjections`
(`RelativeCohomologySpectralSum`) then gives the direct sum.

## Notation

- `S∞ = harrisUnitarySmoothQuotient n I d Δ`: the smooth functions on the quotient.
- `R` and `R∞`: right translation by `G¹` and by the compact group
  `K = harrisUnitaryCompact n I d` on `S∞`.
- `π`: a Lie action on `S∞` differentiating right translation
  (`IsHarrisUnitarySmoothQuotientDifferential`).
- `L : HarrisUnitaryQuotientL2 n I d Δ`: a square-integrable realization, with unitary right
  action `L.rightAction` on `L² = Lp ℂ 2 L.measure` and injective equivariant embedding
  `L.smoothEmbedding : S∞ → L²`.

Relative cohomology is `HarishChandraPair.tensorCohomology` for the pair `P =
harrisUnitaryStabilizerPair n I d`. Its coefficients are a module `V ⊗ W`, where `W` carries a
finite-dimensional representation `ρ` of `G¹` with differential `ξ`, and `K` acts on `W` by
`ρ.comp K.subtype`.

## Generic lemmas on relative cohomology

These lemmas are stated in the namespace `Langlands.Archimedean.HarishChandraPair` for an
arbitrary Harish-Chandra pair `P` and complex coefficient modules.

- `eq_zero_of_forall_rTensor_eq_zero`: if linear maps `p j : M → N j` separate the points of
  `M` and `W` is finite-dimensional, then the maps `p j ⊗ 1` separate the points of `M ⊗ W`.
  The proof expands `M ⊗ W` in a basis of `W` (`TensorProduct.equivFinsuppOfBasisRight`). The
  coordinates of `(p j ⊗ 1) v` are the images under `p j` of the coordinates of `v`.
- `compAlternatingMap_mem_cocycles` from `RelativeCohomologyFiniteVectors`: postcomposition with a coefficient intertwiner maps
  cocycles to cocycles. It follows from `compAlternatingMap_mem_cochains` and
  `chevalleyEilenbergDifferential_compAlternatingMap` (`RelativeCohomologyFiniteVectors`).
- `tensorCohomology_eq_zero_of_projections`: let `ι j : V j → V` and `p j : V → V j` be
  coefficient intertwiners. Assume:
  - the `p j` separate the points of `V`;
  - (`hlift`) a cocycle `c` of positive degree is a coboundary whenever every
    `((ι j ∘ p j) ⊗ 1) ∘ c` is a coboundary.

  Then a class of `H^q(𝔤, K; V ⊗ W)` whose images under all `p j ⊗ 1` vanish is zero. In
  degree `0` the coboundaries are `0`. Each value of the cocycle has all its images under
  `p j ⊗ 1` equal to `0`, so it vanishes by `eq_zero_of_forall_rTensor_eq_zero`. In degree
  `q + 1`, suppose `(p j ⊗ 1) ∘ c = d b_j`. Then `((ι j ∘ p j) ⊗ 1) ∘ c = d((ι j ⊗ 1) ∘ b_j)`,
  and `hlift` applies.
- `tensorCohomologyEquivDirectSumOfProjections`: under the further hypotheses `p j ∘ ι j = id`,
  `p j ∘ ι k = 0` for `j ≠ k`, and finite-dimensionality of `H^q(𝔤, K; V ⊗ W)`, the
  cohomology is isomorphic to `⨁ j, H^q(𝔤, K; V j ⊗ W)`. This is
  `cohomologyEquivDirectSumOfProjections` applied to the intertwiners `ι j ⊗ 1` and `p j ⊗ 1`,
  with detection of classes given by `tensorCohomology_eq_zero_of_projections`.

## Orthogonal decompositions

- `eq_of_mem_of_sub_mem_orthogonal`: if `u, u' ∈ K` and `x - u, x - u' ∈ Kᗮ`, then `u = u'`.
- `eq_zero_of_forall_mem_orthogonal`: a vector orthogonal to every summand of a Hilbert sum of
  subspaces (`IsHilbertSum`) is zero. The vector is the sum of a convergent series of elements
  of the summands. Its inner product with itself is the sum of its inner products with these
  elements, which are all `0`.

## Smooth projections

- `HarrisUnitaryQuotientL2.rightAction_mem_orthogonal`: the orthogonal complement of an
  invariant subspace is invariant, since `L.rightAction` is unitary.
- `HarrisUnitaryQuotientL2.HasSmoothDecomposition L H`: every `f : S∞` has `h : S∞` with
  `L.smoothEmbedding h ∈ H` and `L.smoothEmbedding f - L.smoothEmbedding h ∈ Hᗮ`. This is the
  conclusion of statement A for `H`.
- `harrisUnitarySmoothProjection L hA` sends `f` to the chosen `h`. It is linear, because the
  decomposition is unique (`eq_of_mem_of_sub_mem_orthogonal`) and `L.smoothEmbedding` is
  injective. It is characterized by its decomposition (`harrisUnitarySmoothProjection_eq`,
  with `_mem`, `_sub_mem`, `_eq_self` and `_eq_zero`). Its class is the orthogonal projection
  of the class of `f` (`smoothEmbedding_harrisUnitarySmoothProjection`).
- `starProjection_rightAction`: the orthogonal projection onto a closed invariant subspace
  commutes with right translation. Consequently `harrisUnitarySmoothProjection_rightAction`
  holds: the smooth projection commutes with `R`.
- `harrisUnitarySmoothProjection_lie`: the smooth projection commutes with `π`. This is
  `lie_apply_comm_of_smoothEmbedding` (`HarrisUnitarySmoothDifferential`) applied to the
  orthogonal projection.

## Smooth parts as coefficient modules

- `harrisUnitarySmoothPart L H`: the smooth functions whose class lies in `H`, that is
  `H.comap L.smoothEmbedding`. It is stable under `R∞` (`harrisUnitarySmoothPart_compact`)
  and under `π` (`harrisUnitarySmoothPart_lie`, from `smoothEmbedding_lie_mem`).
- `harrisUnitarySmoothPartInclusion` and `harrisUnitarySmoothPartProjection` are the inclusion
  of the smooth part and the corestricted smooth projection, as coefficient intertwiners
  between `(R∞, π)` and the restricted actions (`harrisUnitaryRestrictCompact`,
  `BGChase.restrictLie`).
- `harrisUnitarySmoothPartInclusion_comp_projection`: inclusion after projection is
  `harrisUnitarySmoothProjection`.
- `harrisUnitarySmoothPartProjection_comp_inclusion`: projection after inclusion is the
  identity.
- `harrisUnitarySmoothPartProjection_comp_inclusion_eq_zero`: the projection onto `H` vanishes
  on the smooth part of a subspace `H'` orthogonal to `H`.

## Compact-finite constituents

- `harrisUnitaryConstituent_le_smoothPart`: the constituent `harrisUnitaryConstituent L H`
  (compact-finite smooth functions with class in `H`) lies in the smooth part.
- `harrisUnitaryConstituentInclusion`: this inclusion, as a coefficient intertwiner.
- `harrisUnitaryConstituentInclusion_range`: every compact-finite vector of the smooth part is
  in the range of the inclusion (`FiniteVectors.isFiniteVector_map_iff` for the inclusion of
  the smooth part into `S∞`).
- `harrisUnitaryConstituentCohomologyEquiv`: the relative cohomologies with coefficients in
  the constituent and in the smooth part, tensored with `W`, are isomorphic. This is
  `cohomologyTensorEquivOfFiniteVectors` (`RelativeCohomologyFiniteVectors`). A relative
  cochain takes compact-finite values (Borel–Wallach I.2.2 and I.5.1).

## The decomposition

- `harrisUnitarySmoothCohomologyEquivDirectSum`: let `(H j)` be closed invariant subspaces
  forming a Hilbert sum, each with a smooth decomposition, and assume C1 and C2. Then
  `H^q(𝔤, K; S∞ ⊗ W)` is isomorphic to the direct sum over `j` of the cohomologies of the
  smooth parts of the `H j`, tensored with `W`. The construction applies
  `tensorCohomologyEquivDirectSumOfProjections`. It uses:
  - finiteness from C1;
  - orthogonality of distinct summands from the Hilbert sum;
  - separation of points of `S∞`, from `eq_zero_of_forall_mem_orthogonal` and the
    injectivity of `L.smoothEmbedding`;
  - the hypothesis `hlift`, from C2, with finiteness of `H^{q+1}` from C1 and the smooth
    projections `harrisUnitarySmoothProjection`.
- `harrisUnitarySpectralSummand`: `HarrisUnitaryMatsushimaSummand.ofHilbert`
  (`HarrisUnitarySmoothDifferential`) applied to an irreducible closed invariant subspace, with
  irreducibility and admissibility from statement B.
- `harrisUnitaryMatsushimaSpectrum_of_decomposition`: for any Hilbert decomposition into
  nonzero, closed, invariant, irreducible subspaces, assume A, B, C1 and C2. Then the summands
  `harrisUnitarySpectralSummand` satisfy both conclusions of the target. Their Hilbert spaces
  are the given subspaces. Each isomorphism of cohomologies composes
  `harrisUnitarySmoothCohomologyEquivDirectSum` (with the decompositions from A) with the
  inverses of `harrisUnitaryConstituentCohomologyEquiv` on the summands
  (`DFinsupp.mapRange.linearEquiv`).
- `harrisUnitaryMatsushimaSpectrum_of_inputs`: A, B, C1 and C2 imply
  `HarrisUnitaryMatsushimaSpectrumStatement n I d`. Given `1 < n` and a discrete subgroup `Δ`
  with compact quotient, the proof takes the realization
  `harrisUnitaryQuotientL2 n I d Δ hdisc hcomp` and its decomposition
  `harrisUnitaryQuotientL2_discreteDecomposition` (`HarrisUnitaryQuotientL2`). The index type
  is the set `A` of summands, and the previous theorem applies.

## Implementation notes

- `HarrisUnitaryQuotientL2` measures the quotient with the Borel structure `quotientBorel`.
  The file makes `quotientBorel` a local instance of high priority. Without it, instance search
  for the inner product spaces of a family of subspaces of `L²` finds the quotient measurable
  structure `Quotient.instMeasurableSpace` and fails.
- The generic lemmas are stated for arbitrary coefficient modules. In the specific setting the
  local `AddCommGroup` instance on `S∞` stops `Submodule.Quotient.mk_surjective` from
  elaborating on the cohomology of `S∞ ⊗ W`.
- The main theorem first binds the decomposition with `have` and destructures it afterwards. A
  direct `obtain` on `harrisUnitaryQuotientL2_discreteDecomposition`, whose statement begins
  with a `let`, exceeds the heartbeat limit at `whnf`.

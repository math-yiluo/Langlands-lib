# Orthogonal projections onto invariant subspaces preserve smooth functions

`Langlands.Shimura.Unitary.HarrisUnitarySmoothProjection` proves
`harrisUnitarySmoothProjection_preservesSmooth n I d : HarrisUnitarySmoothProjectionStatement n I d`.
The statement is from `HarrisUnitaryMatsushimaInputs`. Let `G¹ = HarrisUnitaryGroup n I d`, let `Δ`
be a discrete subgroup with compact quotient `Q = Δ \ G¹`, let
`L : HarrisUnitaryQuotientL2 n I d Δ` be a square-integrable realization and let `H` be a
closed subspace of `Lp ℂ 2 L.measure` invariant under every `L.rightAction g`. Then for every
smooth function `F ∈ S∞ = harrisUnitarySmoothQuotient n I d Δ` there is a smooth `h ∈ S∞` with
`L.smoothEmbedding h ∈ H` and `L.smoothEmbedding F - L.smoothEmbedding h ∈ Hᗮ`. In other words,
the orthogonal projection `P` onto `H` maps the class of `F` to the class of `h`. The proof
does not use the hypothesis `1 < n`.

The statement follows from Borel–Wallach, *Continuous cohomology, discrete subgroups, and
representations of reductive groups*, 2nd ed. (2000). In VII.3.1 (printed pp. 142–143) they
deduce from III.7.9 (printed p. 73; it specializes III.7.5 through III.7.8) that the smooth
vectors of the right regular representation on `L²(Δ \ G¹)` are exactly the classes of smooth
functions on the compact quotient. The orthogonal projection onto a closed invariant subspace
commutes with the unitary representation, so it maps smooth vectors to smooth vectors. Hence it
maps the class of a smooth function to the class of a smooth function.

The Lean proof never forms the space of smooth vectors. It writes `F` as a finite sum of Gårding
convolutions, using the Dixmier–Malliavin factorization of smooth compactly supported functions
(Dixmier–Malliavin 1978, Theorem 3.1), and moves `P` past the convolutions. The smoothing step
is the quotient-function form of Gårding's argument (Wallach, *Real Reductive Groups I*, 1988,
§1.6.1, printed p. 31).

## Factorization of smooth functions

`exists_harrisUnitarySmoothQuotient_eq_sum`: for discrete `Δ`, compact `Q` and a Haar measure
`μ` on `G¹`, every `F ∈ S∞` has the form

`F(Δ x) = ∑ᵢ ∫ φᵢ(a) uᵢ(Δ x a) dμ(a)`    (finitely many `i`)

with smooth compactly supported `φᵢ` on `G¹` and `uᵢ ∈ S∞`. The right-hand side is
`∑ᵢ harrisUnitaryRightConvolution Δ μ φᵢ uᵢ x`. The proof:

1. Take the smooth cutoff `β` of `exists_harrisUnitaryCutoff` (`∑_{γ ∈ Δ} β(γ g) = 1`) and the
   smooth compactly supported function `f = β · (F ∘ q)` on `G¹`. Then
   `F(Δ x) = ∑_{γ ∈ Δ} f(γ x)` because `F ∘ q` is left `Δ`-invariant.
2. Apply the Dixmier–Malliavin factorization (Theorem 3.1 of Dixmier–Malliavin 1978)
   `IsExpLieAlgebra.exists_eq_sum_convolutionIntegral` to `x ↦ f(x⁻¹)`. Evaluating at `x⁻¹`
   gives `f(x) = ∑ᵢ ∫ φᵢ(y) ψ̌ᵢ(x y) dμ(y)` with `ψ̌ᵢ(z) = ψᵢ(z⁻¹)` smooth and compactly
   supported.
3. Let `uᵢ` be the periodization of `ψ̌ᵢ` (`harrisUnitaryPeriodization_mem`). For fixed `x`,
   only the `γ` in the finite set of elements of `Δ` lying in the compact set
   `(⋃ᵢ supp ψ̌ᵢ) · (x · ⋃ᵢ supp φᵢ)⁻¹` contribute to either side. The sum over `γ` is therefore
   a finite sum, and it interchanges with the integrals (`integral_finsetSum`).

## Proof of the statement

Fix `c > 0` with `L.measure` compatible with `μ = c • haar` and counting measure
(`exists_harrisUnitaryQuotientL2_isCompatible`). Factor `F` as above and set
`Tᵢ v = ∫ φᵢ(g) • L.rightAction g v dμ(g)` on `Lp ℂ 2 L.measure`.

- The class of a finite sum `∑ᵢ Tᵢ vᵢ` is represented almost everywhere by
  `z ↦ ∑ᵢ harrisUnitaryQuotientConvolution Δ μ φᵢ vᵢ z`
  (`harrisUnitaryQuotientL2_integral_ae_eq`, by induction over the finite index set).
- `L.smoothEmbedding F = ∑ᵢ Tᵢ (L.smoothEmbedding uᵢ)`. Both sides are represented by `F`:
  the convolution of the class of `uᵢ` equals the convolution of `uᵢ` itself
  (`harrisUnitaryQuotientConvolution_congr`), and the factorization identifies the sum with
  `F`.
- `P (Tᵢ v) = Tᵢ (P v)`. A continuous linear map commutes with the Bochner integral
  (`ContinuousLinearMap.integral_comp_comm`), and `P` commutes with each `L.rightAction g`
  (`starProjection_commutes_of_invariant`, which uses that `H` is closed and invariant and
  that the action preserves inner products).
- Hence `P (L.smoothEmbedding F) = ∑ᵢ Tᵢ (P (L.smoothEmbedding uᵢ))`. This class is
  represented by `h = ∑ᵢ harrisUnitaryQuotientConvolution Δ μ φᵢ (P (L.smoothEmbedding uᵢ))`.
  Each summand lies in `S∞` by `harrisUnitaryQuotientConvolution_mem`, so `h ∈ S∞` and
  `P (L.smoothEmbedding F) = L.smoothEmbedding h`.
- Finally `P x ∈ H` and `x - P x ∈ Hᗮ` for every `x` (`Submodule.starProjection_apply_mem`,
  `Submodule.sub_starProjection_mem_orthogonal`).

The theorem uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

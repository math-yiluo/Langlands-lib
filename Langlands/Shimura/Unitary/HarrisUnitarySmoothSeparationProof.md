# Separation of coboundaries for the smooth functions on a compact quotient of the norm-one group

Module `Langlands.Shimura.Unitary.HarrisUnitarySmoothSeparationProof`.

## Main result

`harrisUnitarySmoothSeparation n I d : HarrisUnitarySmoothSeparationStatement n I d`, for every
`n`, `I` and `d`.

The statement is in `Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaInputs` (see
`HarrisUnitaryMatsushimaInputs.md`). It is Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, 2nd ed., AMS 2000, Lemma VII.3.3 (printed
p. 144), for the norm-one Harris group `G¹ = HarrisUnitaryGroup n I d`. Assume `1 < n`, let `Δ`
be a discrete subgroup of `G¹` with compact quotient, `S∞ = harrisUnitarySmoothQuotient n I d Δ`
the smooth functions on `Δ \ G¹` with a Lie action `π` of `𝔤¹` differentiating right translation,
`L` a square-integrable realization of `Δ \ G¹`, `(H j)` a Hilbert decomposition of
`Lp ℂ 2 L.measure` into closed `G¹`-invariant subspaces and `p j` linear maps of `S∞` whose classes
are the orthogonal projections onto `H j`. Let `W` be a finite-dimensional representation of `G¹`
with differential `ξ`, and assume that the relative cohomology `H^{q+1}(𝔤, K; S∞ ⊗ W)` is
finite-dimensional. Then a relative cocycle `c` of degree `q + 1` with values in `S∞ ⊗ W` such
that every `(p j ⊗ 1) ∘ c` is the differential of a relative cochain of degree `q` is itself the
differential of a relative cochain of degree `q`.

## Proof

The theorem applies two results of the Library:

- `harrisUnitarySmoothSeparation_of_completeness` (module
  `Langlands.Shimura.Unitary.HarrisUnitarySmoothSeparationReduction`) derives
  `HarrisUnitarySmoothSeparationStatement n I d` from
  `HarrisUnitarySmoothCompletenessStatement n I d`, following Borel–Wallach's proof of VII.3.3:
  under the completeness statement, `S∞` is a Fréchet space for the seminorms
  `f ↦ ‖ι(π(X₁) ⋯ π(X_m) f)‖`; the cocycle is the limit of the cocycles `(∑_{j ∈ F} p j ⊗ 1) ∘ c`
  over finite sets `F`, each a coboundary; and since the coboundaries have finite codimension
  in the cocycles, they are closed (`HarishChandraPair.exists_cochain_of_tendsto`, module
  `Langlands.Representation.Archimedean.RelativeCoboundaryClosure`, through
  `Langlands.Analysis.isClosed_range_of_finite_cokernel`). See
  `HarrisUnitarySmoothSeparationReduction.md`.
- `harrisUnitarySmoothCompleteness` (module
  `Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessProof`) proves
  `HarrisUnitarySmoothCompletenessStatement n I d`: a sequence of smooth functions whose images
  under every word `π(X₁) ⋯ π(X_m)` are Cauchy in `L²` converges, with all these images, to a
  smooth function (Borel–Wallach III.7.5, III.7.9 and VII.3.1). See
  `HarrisUnitarySmoothCompletenessProof.md`.

The proof term is `harrisUnitarySmoothSeparation_of_completeness
(harrisUnitarySmoothCompleteness n I d)`. It uses the axioms `propext`, `Classical.choice` and
`Quot.sound`.

# Linear relations among finitely many characters on a dense open set

The module `Langlands.JacquetLanglands.FiniteCharacterExtension` (namespace
`Langlands.JacquetLanglands`) proves that a linear relation among the distribution characters of
finitely many finite-dimensional smooth representations, valid on the test functions supported in
a dense open set, holds for all test functions.

The intended application is to the unit group `Dˣ` of a central division algebra over a
nonarchimedean local field, whose irreducible smooth representations are finite-dimensional and
whose regular set is open and dense: an identity of characters tested only against
regular-supported test functions (the test functions of
`Langlands.JacquetLanglands.DivisionRegularTransferStatement` and
`JacquetLanglandsMatchingTraceStatement`) then holds for all test functions, provided only finitely
many representations occur. With infinitely many representations the conclusion fails: by the
Plancherel formula on `Dˣ/Fˣ`, for a fixed central character, `∑_τ dim τ · Θ_τ(f) = 0` for every
test function `f` vanishing near the centre.

## Declarations

- `test_eq_clopenCutoff_add`: a test function is the sum of its cutoffs
  (`Langlands.Whittaker.BruhatCompatibleSupport.clopenCutoff`) to a clopen set and to its
  complement.
- `distribution_eq_zero_of_hasLocalValue_zero`: on a Hausdorff, locally compact, totally
  disconnected space, a distribution whose local value (`HasLocalValue`, module
  `Langlands.JacquetLanglands.LocalCharacter`) is `0` at every point is `0`.
- `sum_distribution_eq_zero_of_dense`: let `G` be a Hausdorff, locally compact, totally
  disconnected topological group with its Borel σ-algebra, `τ i` (`i` in a finite type) smooth
  admissible representations of `G` on finite-dimensional complex vector spaces, `a i ∈ ℂ`, and
  `R ⊆ G` dense and open. For every Haar measure `μ`, if
  `∑ i, a i * Character.distribution μ (τ i) _ f = 0` for every test function `f` with support in
  `R`, then this holds for every test function `f`.

## Proofs

**Vanishing.** Each point `x` has an open neighbourhood `U x` on which the distribution `Φ` is
`0` on test functions supported there, and a compact clopen neighbourhood `W x ⊆ U x`
(`exists_isCompact_isClopen_subset`). The compact support of a test function `f` is covered by
finitely many `W x`, `x ∈ s`. By induction on `s`, a test function `g` supported in
`⋃_{x ∈ s} W x` satisfies `Φ g = 0`: write `g` as its cutoff to `W x₀`, supported in `U x₀`, plus
its cutoff to the complement, supported in the union over the remaining points.

**Characters.** Put `Φ = ∑ a i • Θ_{τ i}` and `φ(g) = ∑ a i · trace τ i(g)`. By
`hasCharacterValue_trace`, `Θ_{τ i}` has the local value `trace τ i(g)` at every `g`; intersecting
the finitely many neighbourhoods, `Φ` has the local value `φ(g)` at `g`. At `g ∈ R`, the
hypothesis gives `Φ` the local value `0` (neighbourhood `R`), so `φ(g) = 0` by uniqueness of local
values (`HasLocalValue.unique`, for the Haar measure). `φ` is locally constant: on the
neighbourhood `U` of `g` witnessing the local value `φ(g)`, `Φ` has the local value `φ(g)` at every
`g' ∈ U`, so `φ(g') = φ(g)`. A locally constant function vanishing on a dense set vanishes
everywhere, so `Φ` has the local value `0` everywhere and `Φ = 0`.

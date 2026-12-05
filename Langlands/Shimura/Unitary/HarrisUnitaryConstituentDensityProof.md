# Density of the compact-finite smooth constituent: proof

Module `Langlands.Shimura.Unitary.HarrisUnitaryConstituentDensityProof` (namespace
`Langlands.Shimura`) proves

`harrisUnitaryConstituentDense n I d : HarrisUnitaryConstituentDenseStatement n I d`.

The statement is in `HarrisUnitaryConstituentDensityStatement`. Assume `1 < n`, let `Δ` be a
discrete subgroup of `G¹ = HarrisUnitaryGroup n I d` with compact quotient, let
`L : HarrisUnitaryQuotientL2 n I d Δ` be a square-integrable realization and let `H` be a closed
subspace of `Lp ℂ 2 L.measure` invariant under every `L.rightAction g`. Then

`H ≤ ((harrisUnitaryConstituent L H).map L.smoothEmbedding).topologicalClosure`:

every element of `H` is a limit of classes of compact-finite smooth functions whose class lies
in `H`. The theorem uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Notation

`ι = L.smoothEmbedding`, `R = L.rightAction`, `S∞ = harrisUnitarySmoothQuotient n I d Δ`,
`K = harrisUnitaryCompact n I d`, and `P` is the orthogonal projection onto `H` (it exists
because `H` is closed in a complete space).

## Step 1: smooth classes are dense in `H`

`mem_closure_harrisUnitarySmooth_of_mem`: every `x ∈ H` lies in the closure of
`ι({F ∈ S∞ | ι F ∈ H})`.

The range of `ι` is dense in `L²` (`dense_range_harrisUnitaryQuotientL2_smoothEmbedding`), so
`x = P x` lies in the closure of `P(range ι)`, since `P` is continuous. For `F ∈ S∞`,
`harrisUnitarySmoothProjection_preservesSmooth` gives `h ∈ S∞` with `ι h ∈ H` and
`ι F - ι h ∈ Hᗮ`, so `P (ι F) = ι h` (`Submodule.eq_starProjection_of_mem_orthogonal`). Hence
`P(range ι)` is contained in `ι({F | ι F ∈ H})`.

## Step 2: smooth classes in `H` are limits of the constituent

`mem_closure_harrisUnitaryConstituent_of_smooth`: let `ν` be a finite, left-invariant measure on
`K` that is positive on nonempty open sets. If `F ∈ S∞` and `ι F ∈ H`, then `ι F` lies in the
closure of `ι(harrisUnitaryConstituent L H)`.

Given `ε > 0`, `exists_finiteWeight_harrisUnitaryCompact_average_near` gives a weight `a` on
`K` with finite-dimensional left-translation span such that
`‖∫ a(k) • R k (ι F) dν(k) - ι F‖ < ε`. Let `F_a = harrisUnitarySmoothCompactAverage Δ ν F a`,
the function `z ↦ ∫ a(k) F(z k) dν(k)` on the quotient (module
`HarrisUnitaryCompactAverage`). Then:

- `F_a ∈ S∞` and `ι F_a = ∫ a(k) • R k (ι F) dν(k)`
  (`smoothEmbedding_harrisUnitarySmoothCompactAverage`), so `‖ι F_a - ι F‖ < ε`;
- `ι F_a ∈ H`, because `H` is closed and invariant
  (`integral_harrisUnitaryCompact_rightAction_mem`);
- `F_a` is compact-finite (`isFiniteVector_harrisUnitarySmoothCompactAverage`).

So `F_a ∈ harrisUnitaryConstituent L H` (`mem_harrisUnitaryConstituent`), and `ι F_a` is within
`ε` of `ι F`.

## Step 3: the theorem

Take for `ν` the Haar measure of the compact group `K` (finite, left-invariant and positive on
open sets). By Step 1, `x ∈ H` lies in the closure of `ι({F | ι F ∈ H})`. By Step 2, this set
lies in the closed set `closure(ι(harrisUnitaryConstituent L H))`, so its closure does too
(`closure_minimal`). The latter is the topological closure of the image submodule
(`Submodule.topologicalClosure_coe`, `Submodule.map_coe`).

## Source

N. Wallach, *Real reductive groups I*, Pure and Applied Mathematics 132, Academic Press, 1988,
§3.3.5 (printed p. 81): `H_K` is dense in `H`. Wallach derives this from Lemma 1.4.7 (printed
p. 28), `H(γ) = π(α_γ) H` for the normalized character `α_γ` of a `K`-type `γ`, which shows that
`H(γ) ∩ H^∞` is dense in `H(γ)`. The Lean proof follows the same two ingredients in a different
form. Smooth vectors are dense, through the smooth-function model of A. Borel and N. Wallach,
*Continuous cohomology, discrete subgroups, and representations of reductive groups*, 2nd ed.,
Mathematical Surveys and Monographs 67, AMS, 2000, VII.3.1 (printed p. 143): orthogonal
projection onto `H` preserves classes of smooth functions. Averaging over `K` against weights
with finite-dimensional left-translation span produces compact-finite vectors; these weights
replace the characters `α_γ`, and their uniform density replaces the Peter–Weyl theorem.

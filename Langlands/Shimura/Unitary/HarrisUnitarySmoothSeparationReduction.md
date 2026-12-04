# Separation of coboundaries from the completeness of the smooth functions

Module `Langlands.Shimura.Unitary.HarrisUnitarySmoothSeparationReduction`.

## Main result

`harrisUnitarySmoothSeparation_of_completeness`:

`HarrisUnitarySmoothCompletenessStatement n I d → HarrisUnitarySmoothSeparationStatement n I d`.

The separation statement is Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed., Lemma VII.3.3 (printed p. 144), for a discrete
subgroup `Δ` of the norm-one group `G¹` with compact quotient (see
`HarrisUnitaryMatsushimaInputs.md`). The completeness statement says that the smooth functions
`S∞` are complete for the seminorms `f ↦ ‖ι(π(X₁) ⋯ π(X_m) f)‖`
(see `HarrisUnitarySmoothCompletenessStatement.md`). The proof follows Borel–Wallach's proof
of VII.3.3.

## Words in the Lie action

- `harrisUnitaryWord_comm`: an operator `T` on `S∞` commuting with every `π(X)` commutes with
  every word `π(X₁) ⋯ π(X_m)`.
- `harrisUnitaryWord_rightAction`: `π(X₁) ⋯ π(X_m) R(g) = R(g) π(Ad(g⁻¹) X₁) ⋯ π(Ad(g⁻¹) X_m)`,
  from the covariance `R(g) π(X) = π(Ad(g) X) R(g)` (`smoothRightAction_lie`).

## The smooth functions as a Fréchet space

`HarrisUnitarySmoothWordSpace π L` is a type synonym of `S∞` (for the Lie action `π` and the
realization `L`). Let `b = Module.finBasis ℂ 𝔤¹` and `N` its cardinality. The `coordinates`
map `f` to the family `u ↦ ι(π(b u₀) ⋯ π(b u_{m-1}) f)` indexed by the words
`u : List (Fin N)`. The synonym carries the uniform structure induced by these coordinates;
they are injective (the empty word gives `ι`, which is injective). So the synonym is a
Hausdorff uniform additive group with continuous scalar multiplication, locally convex over
`ℝ`, and first countable (countably many coordinates, each in a normed space).

- `continuous_word`, `continuous_wordEmbedding`: for every word `w` in `𝔤¹`,
  `f ↦ ι(π(X₁) ⋯ π(X_m) f)` is continuous. By induction on `w`: the first letter `X` is
  expanded along the basis, `X = ∑ i, Xᵢ b i`, so that
  `ι(π(b u) π(X) g) = ∑ i, Xᵢ ι(π(b (u ++ [i])) g)`.
- `continuous_lift_lie`: every `π(X)` is continuous (the word `[X]` composed with each
  coordinate).
- `continuous_lift_rightAction`: every right translation `R(g)` is continuous, by
  `harrisUnitaryWord_rightAction`, the equivariance of `ι` and the continuity of
  `L.rightAction g`.
- `completeSpace_of_completeness`: under the completeness hypothesis the synonym is complete.
  Its uniformity is countably generated, so it suffices that Cauchy sequences converge
  (`UniformSpace.complete_of_cauchySeq_tendsto`). A Cauchy sequence is Cauchy for every word,
  the word maps being continuous additive maps; the hypothesis gives a limit `g` for every
  word, in particular for the basis words, which is convergence in the synonym.

`lift π L A` is an operator `A` on `S∞` seen as an operator on the synonym.

## The reduction

Fix the data of `HarrisUnitarySmoothSeparationStatement`: the Hilbert sum `H j` of closed
invariant subspaces, the smooth projections `p j`, the coefficients `(ρ, ξ)` on `W`, the degree
`q` with `H^{q+1}(𝔤, K; S∞ ⊗ W)` finite-dimensional, the cocycle `c` and the cochains `b j`
with `d (b j) = (p j ⊗ 1) ∘ c`.

1. The orthogonal projection onto `H j` commutes with right translation (the action is
   unitary and preserves `H j`), and `ι (p j f)` is the orthogonal projection of `ι f`
   (`Submodule.eq_starProjection_of_mem_orthogonal`). Hence `p j` commutes with every `π(X)`
   (`lie_apply_comm_of_smoothEmbedding`) and with every `R(g)` (injectivity of `ι`).
2. For a finite set `F` of indices, `A F = ∑_{j ∈ F} p j` is a coefficient intertwiner, and so
   is `A F ⊗ 1` on `S∞ ⊗ W` (`tensorCoefficientIntertwiners`). Hence
   `s F = (A F ⊗ 1) ∘ c` is a cocycle (`compAlternatingMap_mem_cochains`,
   `chevalleyEilenbergDifferential_compAlternatingMap`), and it is the differential of the
   cochain `∑_{j ∈ F} b j`.
3. For every smooth `v`, `A F v → v` in the synonym as `F` grows (filter `atTop` on finite
   sets). Since `A F` commutes with words, the coordinates of `A F v` are
   `∑_{j ∈ F} P_j (ι(π(b u) v))`, where `P_j` is the orthogonal projection onto `H j`. These
   converge to `ι(π(b u) v)` because the `H j` form a Hilbert sum
   (`Langlands.TraceFormula.IsotypicTrace.hasSum_starProjection_of_isHilbertSum`). By
   `CoefficientTensor.tendsto_rTensor`, `s F x → c x` in `S∞ ⊗ W` for every `x`.
4. `S∞ ⊗ W`, as `CoefficientTensor` of the synonym, is a Fréchet space on which `R(k) ⊗ ρ(k)`
   and `π(X) ⊗ 1 + 1 ⊗ ξ(X)` act continuously (`CoefficientTensor.continuous_map`).
   `HarishChandraPair.exists_cochain_of_tendsto` (module `RelativeCoboundaryClosure`) then
   shows that `c` is a coboundary.

The type synonyms only carry topologies; the cochains, cocycles and the differential are
those of the separation statement, so the conclusion is the statement's conclusion.

## Difference from Borel–Wallach

Borel–Wallach index the decomposition by irreducible representations with vanishing
cohomology and use the projections `pr_S` onto finite partial sums. Here the partial sums are
`∑_{j ∈ F} p j`, and the hypothesis that each `(p j ⊗ 1) ∘ c` is a coboundary replaces the
vanishing of the cohomology of the summands. The Fréchet topology on `S∞` is defined by the
square means of derivatives along words in a basis of `𝔤¹`; its completeness is the
statement `HarrisUnitarySmoothCompletenessStatement`, which Borel–Wallach obtain from
III.7.9 (see VII.3.1).

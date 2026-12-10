# The Hilbert completion of an infinitesimally unitary admissible `(𝔤, K)`-module

Module: `Langlands.Representation.RealReductive.UnitaryCompletion`
(namespace `Langlands.RealReductive.UnitaryCompletion`).

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with `K = R.maximalCompact`
and Lie algebra `𝔤 = R.lieAlgebra`. Let `(ρ, π)` be an admissible `(𝔤_ℂ, K)`-module on `V`
(`R.IsGKModule ρ π`, `IsAdmissibleGKModule ρ`), and `b : InvariantPositiveForm ρ` a positive
definite `K`-invariant Hermitian form with
`b(π(1 ⊗ X) x, y) + b(x, π(1 ⊗ X) y) = 0` for `X ∈ 𝔤`. The module transfers these data to the
Hilbert completion `H = FormCompletion.Completion b.toInnerProductCore` of `(V, b)`, where the
construction of the unitary globalization (Wallach, *Real Reductive Groups I*, 6.A.4) takes
place.

## Definitions

- `lieOp R π : 𝔤 →ₗ[ℝ] End_ℂ V`, `X ↦ π(1 ⊗ X)` (`lieOp_apply`), and `lieBr R`, the bracket
  of `𝔤` as a real bilinear map (`lieBr_apply`). `lieOp_lie`: `lieOp` carries the bracket to
  the commutator.
- `kRep b`: the unitary representation of `K` on `H` extending `ρ`
  (`FormCompletion.extendRep b`).
- `skewSeries b hGK hadm hb : SkewSeries 𝔤 V H`. It packages the inclusion
  `FormCompletion.embed` (dense range), the operators `lieOp R π`, the bracket `lieBr R`, the
  skewness of each `π(1 ⊗ X)` for the inner product of `H`, and a factorial bound with a
  positive growth constant. Its isometries `U Z` (defined for `R ‖Z‖ < 1` in
  `Langlands.Analysis.SkewExponential`) are the operators that the construction assigns to
  `exp Z`.

## Main results

- `continuous_kRep`: `(k, h) ↦ kRep b k h` is jointly continuous on `K × H`.
- `exists_factorialBound`: there is `c > 0` such that
  `FactorialBound (embed.restrictScalars ℝ) (realOp (lieOp R π)) c` holds: for every `v ∈ V`
  there is `C` with `‖π(1 ⊗ Z₀) ⋯ π(1 ⊗ Z_{n-1}) v‖_b ≤ C cⁿ n! ∏ ‖Zᵢ‖` for all `Zᵢ ∈ 𝔤`.

## Proofs

- `continuous_kRep` uses `FormCompletion.continuous_extendRep`. Each `x ∈ V` is `K`-finite with
  continuous coefficients (the first two conditions of `IsGKModule`), so its orbit map into
  `H` is continuous (`FormCompletion.continuous_orbit_of_isFiniteVector`).
- `exists_factorialBound`. Choose a basis `Y` of `𝔤` that is orthonormal for the trace form
  and adapted to `𝔨₀ ⊕ 𝔭` (`InfinitesimalBound.IsAdapted.exists`). The skewness of `b` makes
  each `π(1 ⊗ X)` skew-adjoint for the inner product space structure of `(V, b)`, so
  `InfinitesimalBound.exists_word_bound` bounds the `b`-norms of basis words by `C cⁿ n!`. These
  norms equal the norms of their images in `H` (`FormCompletion.norm_embed`).
  `factorialBound_of_basis` (from `Langlands.Analysis.OperatorExponential`) extends the bound
  from basis words to all words.

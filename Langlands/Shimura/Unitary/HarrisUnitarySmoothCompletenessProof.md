# Completeness of the smooth functions on a compact quotient of the norm-one group

`Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessProof` proves
`harrisUnitarySmoothCompleteness n I d : HarrisUnitarySmoothCompletenessStatement n I d`. The
statement is in `Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessStatement`. Let
`G¹ = HarrisUnitaryGroup n I d`, `Δ` a discrete subgroup with compact quotient `Q = Δ \ G¹`,
`S∞ = harrisUnitarySmoothQuotient n I d Δ`, `π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞` a Lie action with
`IsHarrisUnitarySmoothQuotientDifferential n I d Δ π`, and `L : HarrisUnitaryQuotientL2 n I d Δ`
with embedding `ι = L.smoothEmbedding`. For a word `w = [X₁, …, X_k]` in `𝔤¹` write
`π(w) = π(X₁) ⋯ π(X_k)` (in Lean `(w.map π).prod`). If `f : ℕ → S∞` is such that `k ↦ ι(π(w) f k)`
is Cauchy in `L²` for every word `w`, then there is `g ∈ S∞` with `ι(π(w) f k) → ι(π(w) g)` for
every word. The proof uses only `0 < n`, which follows from the hypothesis `1 < n` of the statement.

## The derivative of a pull-back

`groupDirectionalValue_harrisUnitaryPullback`: give `G¹` the exponential charts of
`(isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)).chartedSpace` and its
Lie group structure. For `Y` in the Lie model `𝔤₀ = HarrisUnitaryLieModel n I d` and `f ∈ S∞`, the
invariant derivative (`groupDirectionalValue`) along `Y` of the pull-back `x ↦ f(Δ x)` is the
pull-back of `π(Y) f`, where `Y` is viewed in `𝔤¹` by `HarrisUnitaryLieAlgebra.mk`.

Proof. At `x`, the invariant derivative is the manifold derivative at `1` of `u ↦ f(Δ x u)`. The
chart at `1` sends `1` to `0` (`IsExpLieAlgebra.chart_self`), and its inverse is `Z ↦ 1 · exp Z`,
so the manifold derivative is the derivative at `0` of `φ(Z) = f(Δ x exp Z)`. The function `φ` is
smooth because the pull-back is (`contMDiff_harrisUnitarySmoothQuotient_pullback`). By the chain
rule, `t ↦ φ(t Y)` has derivative `Dφ(0) Y` at `0`. The curve `t ↦ exp(t Y)` is tangent to `Y`
(`isHarrisUnitaryTangent_exp`), so by the hypothesis on `π` the same function has derivative
`(π(Y) f)(Δ x)` at `0`. The two derivatives agree by uniqueness (`HasDerivAt.unique`).

## The main argument

`exists_tendsto_smoothEmbedding_of_cauchySeq` proves the conclusion for `0 < n`, discrete `Δ` and
compact `Q`. Write `T : S∞ → C(Q, ℂ)` for the inclusion `harrisUnitarySmoothToContinuous`.

1. **Uniform Cauchy sequences.** The Sobolev bound `exists_norm_le_sum_norm_smoothEmbedding`
   (module `Langlands.Shimura.Unitary.HarrisUnitarySmoothSobolev`) gives words `w_j` and
   constants `B_j ≥ 0` with `‖T u‖ ≤ ∑ⱼ B_j ‖ι(π(w_j) u)‖` in the sup norm. Applied to
   `u = π(w)(f k - f l)` it gives
   `‖T(π(w) f k) - T(π(w) f l)‖ ≤ ∑ⱼ B_j ‖ι(π(w_j ++ w) f k) - ι(π(w_j ++ w) f l)‖`, since
   `π(w_j ++ w) = π(w_j) π(w)` and `T`, `π(w)` and `ι` are linear. The right-hand side tends to
   `0` as `(k, l) → ∞` by the hypothesis for the words `w_j ++ w`
   (`cauchySeq_iff_tendsto_dist_atTop_0`, `squeeze_zero`). So `k ↦ T(π(w) f k)` is Cauchy in the
   Banach space `C(Q, ℂ)` and converges to some `G_w` (`cauchySeq_tendsto_of_complete`).
2. **Smoothness of the limits.** Apply `contMDiff_of_tendstoLocallyUniformly_invariantDerivatives`
   (module `Langlands.Geometry.Manifold.SmoothGroupUniformLimit`) on `G¹`, with the index set of
   words, the functions `x ↦ (π(w) f k)(Δ x)`, the limits `x ↦ G_w(Δ x)` and the step
   `Y ↦ (w ↦ Y :: w)`. Its hypotheses are smoothness of the pull-backs, the derivative identity
   `groupDirectionalValue_harrisUnitaryPullback` (with `π(Y :: w) = π(Y) π(w)`), and locally
   uniform convergence. Convergence in `C(Q, ℂ)` is uniform convergence on the compact `Q`
   (`ContinuousMap.tendsto_iff_tendstoUniformly`), and it stays uniform after composing with the
   quotient map. The theorem gives: every `x ↦ G_w(Δ x)` is smooth, and its invariant derivative
   along `Y ∈ 𝔤₀` is `x ↦ G_{Y :: w}(Δ x)`. By `mem_harrisUnitarySmoothQuotient_iff` each `G_w`
   is a smooth function `g_w ∈ S∞`.
3. **The action on the limits.** For `Y ∈ 𝔤₀`, `π(Y) g_w = g_{Y :: w}`: both pull back to the
   invariant derivative of the pull-back of `g_w`, by `groupDirectionalValue_harrisUnitaryPullback`
   and step 2. The limits are linear in the first letter, `G_{(X + X') :: w} = G_{X :: w} + G_{X' :: w}`
   and `G_{(c X) :: w} = c G_{X :: w}`, by uniqueness of limits (`tendsto_nhds_unique`), because
   `π` is linear. A vector `X` of the real form `harrisUnitaryRealForm n I d` is
   `HarrisUnitaryLieAlgebra.mk Y` for `Y = X.matrices ∈ 𝔤₀` (`harrisUnitaryRealForm_mem_lieModel`).
   The real form spans `𝔤¹` over `ℂ` for `0 < n`, so `harrisUnitaryRealForm_induction` gives
   `π(X) g_w = g_{X :: w}` for every `X ∈ 𝔤¹`.
4. **Words.** Induction on `w` gives `π(w) g_{[]} = g_w`. Put `g = g_{[]}`.
5. **Square-mean convergence.** By `HarrisUnitaryQuotientL2.norm_smoothEmbedding_le`, the `L²` norm of
   `ι(u)` is at most a constant (depending only on `L`) times any bound for `|u|`. Applied to
   `u = π(w) f k - g_w` with the bound `‖T(π(w) f k) - G_w‖` it gives
   `‖ι(π(w) f k) - ι(π(w) g)‖ → 0`.

`harrisUnitarySmoothCompleteness` applies this with `0 < n` from `1 < n`.

## Literature

The statement is the sequential completeness consequence of the identification of the smooth
functions on a compact quotient `Γ \ G` with the smooth vectors of `L²(Γ \ G)`, topologically:
A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, 2nd ed., AMS 2000, Theorem III.7.5 (printed p. 72), Corollary III.7.9 (printed
p. 73) and VII.3.1 (printed p. 143). Their proof of III.7.5 obtains the inclusion of smooth
vectors in smooth sections from Sobolev's lemma and the topological statement from the open mapping
theorem. The proof here obtains the Sobolev bound from the one-parameter parametrix of
`HarrisUnitarySmoothSobolev` and uses uniform convergence of all invariant derivatives instead of
the open mapping theorem.

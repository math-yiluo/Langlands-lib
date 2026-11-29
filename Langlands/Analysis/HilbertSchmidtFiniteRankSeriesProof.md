# Proof of the Hilbert–Schmidt criterion for finite-rank series

`Langlands.Analysis.OperatorIdeals.hilbertSchmidtFiniteRankSeries` proves the
exact proposition `HilbertSchmidtFiniteRankSeriesStatement.{u, v}`, with both
universe parameters free. The Hilbert space is `E : Type u` and the index type
is `ι : Type v`. Let `T : ι → (E →L[ℂ] E)` be a family of operators with
finite-dimensional ranges. Suppose `HasSum T A` holds in operator norm and the
family `sqrt(rank(T j)) * ‖T j‖` is summable. Then `A` satisfies the existing
predicate `IsHilbertSchmidt`. No separability or countability hypothesis is
used.

## Rank bound for one finite-rank operator

The private lemma `sum_sq_norm_apply_le` holds for an orthonormal family
`b : κ → E`, a finite set `s` of indices and an operator `T` with
finite-dimensional range `W`. It states

`∑ i ∈ s, ‖T (b i)‖² ≤ finrank W * ‖T‖²`.

Let `T' : E →L[ℂ] W` be the corestriction of `T` to `W`, and let `c` be
Mathlib's `stdOrthonormalBasis` of `W`, indexed by `Fin (finrank W)`.
Parseval's identity for `c` (`OrthonormalBasis.sum_sq_norm_inner_left`) and
the adjoint identity `ContinuousLinearMap.adjoint_inner_right` give

`‖T (b i)‖² = ∑ j, ‖⟪b i, T'† (c j)⟫‖²`.

After exchanging the two finite sums, Bessel's inequality for `b`
(`Orthonormal.sum_inner_products_le`) bounds the inner sum over `s` by
`‖T'† (c j)‖²`. The operator norm bound (`ContinuousLinearMap.le_opNorm`) gives
`‖T'† (c j)‖ ≤ ‖T'†‖ * ‖c j‖ = ‖T'‖`, because `‖c j‖ = 1` and taking adjoints
preserves the operator norm. In Lean, `ContinuousLinearMap.adjoint` is a
conjugate-linear isometric equivalence `(E →L[ℂ] W) ≃ₗᵢ⋆[ℂ] (W →L[ℂ] E)`, and
`LinearIsometryEquiv.norm_map` gives `‖T'†‖ = ‖T'‖`. Moreover `‖T'‖ ≤ ‖T‖`,
because `T'` has the same values as `T`. Summing the bound `‖T‖²` over the `finrank W` basis vectors of `W`
gives the lemma.

## Evaluation on finitely many basis vectors

For a family `b` and a finite set `s`, the private definition `evaluateFinite b s`
is the continuous linear map

`(E →L[ℂ] E) →L[ℂ] PiLp 2 (fun _ : s => E)`, `S ↦ (S (b i))_{i ∈ s}`.

It is built from the evaluation maps `ContinuousLinearMap.apply`, followed by
the identification of the product with the `L²` product `PiLp 2`. The private
lemma `norm_evaluateFinite_le` uses `PiLp.norm_sq_eq_of_L2` to identify
`‖evaluateFinite b s T‖²` with `∑ i ∈ s, ‖T (b i)‖²`. By
`sum_sq_norm_apply_le`, for orthonormal `b` and finite-rank `T` this gives

`‖evaluateFinite b s T‖ ≤ sqrt(rank T) * ‖T‖`.

## The series

The main theorem takes a Hilbert basis `b` of `E` indexed by a subset of `E`,
from Mathlib's `exists_hilbertBasis`. This basis is the witness required by
`IsHilbertSchmidt`. Let `B = ∑' j, sqrt(rank(T j)) * ‖T j‖`. Mathlib's
`summable_of_sum_le` reduces summability of the nonnegative family
`‖A (b i)‖²` to the bound `B²` on every finite partial sum.

Fix a finite set `s` of basis indices and put `L = evaluateFinite b s`. The
previous lemma bounds `‖L (T j)‖` by the `j`-th term of the summable family, so
the family `‖L (T j)‖` is summable by comparison. Continuity of `L` turns
`HasSum T A` into `HasSum (fun j => L (T j)) (L A)` (`HasSum.mapL`). The
triangle inequality for sums (`norm_tsum_le_tsum_norm`) and term-by-term
comparison of the two sums give `‖L A‖ ≤ B`. Finally
`∑ i ∈ s, ‖A (b i)‖² = ‖L A‖² ≤ B²`.

The proof shows more than the statement asserts: on this basis,
`∑' i, ‖A (b i)‖²` is at most the square of the rank-weighted sum `B`. The
theorem records only the `IsHilbertSchmidt` conclusion.

## Provenance

This is an internal proof of the derived estimate described in the statement's
Markdown. The rank bound `‖T‖_HS² ≤ rank(T) ‖T‖²` for a finite-rank operator is
a standard operator-ideal inequality. The argument works with finite
Hilbert-basis subsets throughout and uses no basis independence of the
Hilbert–Schmidt norm, no singular-value decomposition and no trace-class
theory.

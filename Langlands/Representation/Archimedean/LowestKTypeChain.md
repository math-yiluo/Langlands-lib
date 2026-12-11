# The long intertwiner does not vanish on the lowest `U(n)`-type

Module: `Langlands.Representation.Archimedean.LowestKTypeChain`, namespace
`Langlands.Archimedean.LowestKType`.

Fix characters `d : Fin n → ComplexCharacterData` and a permutation `σ₀` such that the weights
of `d ∘ σ₀` are the minor weights of `(c, e)`: `(d (σ₀ k)).weight = minorWeight c e k`. For a
permutation `π`, the weights of `(d ∘ π) ∘ (π⁻¹ σ₀)` are the same (`weight_perm`). So the
standard module of `d ∘ π` has lowest vectors for the permutation `π⁻¹ σ₀`
(`exists_lowestVector`).

## Definitions

* `Reach d σ₀ c e π π'`: every `f` with `IsLowestVector (List.ofFn (d ∘ π)) (π⁻¹ σ₀) c e f`
  has some intertwining map `T : X(List.ofFn (d ∘ π)) → X(List.ofFn (d ∘ π'))` with `T f ≠ 0`.
* `energy π = ∑_p p · π(p)`.

## Results

* `IsLowestVector.ne_zero`: a lowest vector is nonzero. Evaluate at `P_{σ⁻¹} w₀`, where the
  value is `M(w₀) ≠ 0`.
* `reach_refl`: `Reach π π`, with the identity map.
* `reach_trans`: `Reach π π'` and `Reach π' π''` give `Reach π π''`.
* `reach_swap`: if `Re t_p ≥ Re t_q` for all `p ≤ q`, then for `j = i + 1` with `π i < π j`,
  `Reach π (π ∘ (i j))`.
* `energy_mul_swap_lt`: under the same condition on `i`, `j`, `π`,
  `energy (π ∘ (i j)) < energy π`.
* `eq_revPerm_of_no_ascent`: a permutation with `π (i + 1) < π i` for all `i` is the reversal
  `Fin.revPerm`.
* `reach_revPerm`: if `Re t_p ≥ Re t_q` for all `p ≤ q` (Langlands order), then
  `Reach π Fin.revPerm` for every `π`.

## Proof

* `reach_trans`: let `T₁ f ≠ 0`, and let `f'` be a lowest vector of the middle module
  (`exists_lowestVector`). By multiplicity one along `U(n)`-equivariant maps
  (`exists_smul_of_equivariant`, module `LowestKTypeTransport`), `T₁ f = α f'`, and `α ≠ 0`.
  With `T₂ f' ≠ 0`, the composite `T₂ ∘ T₁` is intertwining and `T₂(T₁ f) = α T₂ f' ≠ 0`.
* `reach_swap`: `exists_swap_lowest` (module `LowestKTypeSwap`) for `b = d ∘ π`. Here
  `Re(t_{π i} - t_{π j}) ≥ 0` because `π i < π j`.
* `energy_mul_swap_lt`: only the terms at `i` and `j` change, and
  `i π(j) + j π(i) < i π(i) + j π(j)` because `j = i + 1` and `π i < π j`.
* `eq_revPerm_of_no_ascent`: `π` is strictly decreasing, hence equal to the reversal
  (`Tuple.unique_antitone`).
* `reach_revPerm`: strong induction on `energy π`. If some adjacent pair has `π i < π (i + 1)`,
  then `reach_swap`, the induction hypothesis for `π ∘ (i i+1)` and `reach_trans` apply.
  Otherwise `π = Fin.revPerm` and `reach_refl` applies.

## Provenance

The long intertwining operator from a standard module in the Langlands order to the reversed
one factors as a product of rank-one operators, and its image is the Langlands quotient. The
argument used here is derived. It checks non-vanishing on the lowest `U(n)`-type step by step,
along a bubble sort of the positions. The lowest `K`-type of a Langlands quotient is that of its
standard module: D. A. Vogan, Jr., *The unitary dual of GL(n) over an archimedean field*,
Invent. Math. 83 (1986), 449–505, Theorem 6.4(a), p. 464.

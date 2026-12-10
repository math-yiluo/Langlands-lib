# The open-cell form of the two-block intertwining integral and normalized operators

This module compares the open-cell form `openCellIntertwining A` (module `JointOpenCell`) of an archimedean intertwining integral `A` for the interchange `swapBlocks` of the two blocks of `blockShape r t` with the numerator of a presentation of the normalized operator. The open-cell form is `A` composed with left translation by the sign block scalar `swapSigns K t`. It is the archimedean local factor of the joint factorization of the block-swap constant term. The comparison is the archimedean case of the normalization of intertwining operators by `L`- and `ε`-factors (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1, p. 607, where the normalization is defined with the self-dual measure and the archimedean Weil parameters), specialized to two blocks.

`K` is `ℝ` or `ℂ` (`RCLike K`), with its Borel σ-algebra.

## Definition

- `openCellNumerator P s`: for a meromorphic presentation `P` of operators for `swapBlocks` on blocks `π` of `blockShape r t`, the linear map `P.num s` composed with left translation by the sign block scalar `swapSigns K t`. It is the numerator analogue of the open-cell form `openCellIntertwining`.

## Results

- `compactRestriction_translateByBlockScalar`: for a block scalar `a` whose entries have absolute value one, the compact picture of the left translate `translateByBlockScalar a f` at `k` is the compact picture of `f` at `a k`.
- `compactRestriction_translateByBlockScalar_congr`: if two sections `f`, `f'` (possibly at different parameters) have the same compact picture, so do their translates by `a`. Hence the translate of a flat family (a family with a fixed compact picture) is again flat.
- `exists_openCellIntertwining_eq_num`: let `S` be a parameter system for `K`, `a ∈ Kˣ`, and let `P₀`, `P` be presentations of the unnormalized and normalized operators for `swapBlocks` on blocks `π` of `blockShape r t`, with Langlands-parameter witnesses `ds` (`IsNormalizedPresentationWith S a swapBlocks π ds P₀ P`). For every Haar measure `μ` on `K` there are a real `c₀` and a `κ > 0` with `μ = κ · μ_a`, where `μ_a` is the self-dual measure of `ψ_a` (`S.selfDualMeasure a`), and with the following property. Whenever `c₀ < Re (s 0 − s 1)`, every intertwining integral `A` for `μ` at `s` (`IsIntertwiningIntegral μ swapBlocks π s A`) satisfies, for every section `f`,

  `(normalizingDenominator S swapBlocks ds a s · P.den s) • openCellIntertwining A f =
    (κ ^ |InversionCoordinates (blockShape r t) swapBlocks| · normalizingNumerator S swapBlocks ds s) • openCellNumerator P s f`.

## Proofs

`compactRestriction_translateByBlockScalar` is `slice_mul_left_blockScalar` at every unitary point, and the congruence lemma rewrites with it on both sides.

`exists_openCellIntertwining_eq_num` applies the first half of `flatNormalizedComparison` (the cleared comparison of the module `FlatNormalizedComparison`) to the three components of the hypothesis `IsNormalizedPresentationWith`. That gives `c₀` and, for `μ`, the scalar `κ` with `μ = κ · μ_a` and the identity of maps `(L-denominator · P.den) • A = (κ^card · L-numerator) • P.num` whenever `c₀ < Re (s i − s j)` on all inversions `(i, j)` of `swapBlocks`. The only inversion of the adjacent transposition of `Fin 2` is `(0, 1)` (`permutationInversions_swap_adjacent`), so the condition is `c₀ < Re (s 0 − s 1)`. The identity of maps is then evaluated at the sign translate of `f`, which by the definitions of `openCellIntertwining` and `openCellNumerator` is the claim.

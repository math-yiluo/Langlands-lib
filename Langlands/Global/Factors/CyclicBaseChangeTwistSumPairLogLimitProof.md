# The sum over the norm-kernel twists of a self-pair under cyclic base change

Module `Langlands.Global.Factors.CyclicBaseChangeTwistSumPairLogLimitProof`. It proves
`Langlands.Global.CyclicBaseChangeTwistSumPairLogLimitStatement` (module
`Langlands.Global.Factors.SpectralPairLogLimitStatement`) as
`cyclicBaseChangeTwistSumPairLogLimit`. Only the standard axioms are used.

## Helper results (namespace `Langlands.Global.SpectralPairLog`)

- `spectralPoint_pow`: `(q^f)^(-s) = (q^(-s))^f` for a positive integer `q`, through the complex
  exponential and `Real.log_pow`.
- `sum_range_pow_of_pow_eq_one`: if `z^p = 1` then `∑_{e < p} z^e` is `p` when `z = 1` and `0`
  otherwise (`geom_sum_mul`).
- `powerTrace_inv_power`: the inverse power traces of the `f`-th power of a spectrum are its
  inverse power traces at `f` times the exponent.
- `term_eq_mul`: a twisted term is the untwisted term times `ζ_v^k`.
- `liesOver_of_under_eq`: a place of `D` lies over its contraction.

The twist comparison uses `finiteUniformizerValue_pow` and
`cuspidalOperatorRealization_eq_of_realization_eq`. [Cuspidal twist identities](../../Automorphic/CuspidalTwistIdentities.md)

## The proof

Let `p = [D : E]`, `ζ_v = η_v(ϖ_v)` and `f_v` the order of `ζ_v`.

1. *Data.* The weak base change gives spectral systems `s₀` of `S₀` and `t` of `S` with
   `t.IsArithmeticWeakBaseChangeOf s₀`. `cuspidalSelfPair_summable_tendsto` (module
   `CuspidalSelfPairLogLimitProof`) is applied to `S` and `t` over `D` (summability and limit `1`)
   and to `T₀` and `s` over `E` (summability). `IsDeterminantMultiple.eq` identifies `T₀` with the
   twist `S₀.heckeDeterminantTwist ψ`, so outside a finite set the spectrum of `s` at `v` is the
   spectrum of `s₀` multiplied by `ψ_v(ϖ_v)` (`spectralSystem_eigenvalues_eq`).
2. *Order of `ζ_v`.* `η^p = 1` (`IsTrivialOnNorm.pow_finrank_eq_one`), so `ζ_v^p = 1`, `f_v > 0`
   and `|ζ_v| = 1`. Outside a finite set, `HeckeCharacter.cyclicNormKernelUnramifiedOrder` gives
   ramification index `1` and residue degree `f_v` at every place of `D` above `v`.
3. *Finite sets.* `S'₀` is the union of the finite set given by step 1 over `E`, the contractions
   of the finite sets given over `D` (and of the exceptional set of `t`), and the finite set of
   places where one of the relations of steps 1–2 fails. For `S' ⊇ S'₀`, the set `SD` of places
   of `D` whose contraction lies in `S'` is finite (a finite union of the finite sets
   `FinitePlacesAbove D v`).
4. *One place of `D`.* For a place `u` of `D` above `v ∉ S'` and `j ≥ 0`, the term of the
   self-pair series of `t` at `(u, j)` is `f_v` times the term of the self-pair series of `s` at
   `(v, f_v (j + 1) − 1)`: the spectrum of `t` at `u` is the `f_v`-th power of that of `s₀`, the
   twist by `ψ` cancels (`powerTrace_mul_inv_scale`), and `q_u = q_v^(f_v)`
   (`HeckeEulerProduct.residueCardinality_eq`, `Ideal.absNorm_pow_inertiaDeg`,
   `spectralPoint_pow`).
5. *Counting places.* By `finitePlacesAbove_sum_ramification_inertia`, the number of places of `D`
   above `v ∉ S'` times `f_v` is `p`.
6. *The identity.* For real `σ > 1`, summing the series of `t` along the fibres of the contraction
   (`HasSum.tsum_fiberwise`, `tsum_const`), each fibre has the number of places above `v` as
   cardinality, so the series of `t` is `∑_{(v, j)} p · term_s(v, f_v (j + 1) − 1)`. On the other
   side, the twisted series of `s` are summable (`|ζ_v| = 1`), and
   `∑_{e < p} term_{η^e} = (∑_{e < p} ζ_v^(e k)) term_1`, which is `p · term_1` when `f_v ∣ k`
   and `0` otherwise (`sum_range_pow_of_pow_eq_one`). The map
   `(v, j) ↦ (v, f_v (j + 1) − 1)` is injective with range containing the support, so
   `Function.Injective.tsum_eq` identifies the two sums.
7. *The limit.* Dividing by `log (1 / (σ − 1))`, the sum over `e` of the normalized twisted series
   of `s` equals the normalized self-pair series of `t` for `σ > 1`, which tends to `1`.

## Sources

- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Stud. 120 (1989), Chapter III, Lemma 4.3, printed p. 204 (PDF p. 218).
  Registered `arthur-clozel-1989-base-change`.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), 499–558, §5, Lemma (5.2) and Theorem (5.3),
  printed pp. 554–556 (PDF pp. 56–58): the absolute convergence of the self-pair series used in
  steps 1 and 6 (through `cuspidalSelfPair_summable_tendsto`). Registered
  `provided-6d5abbbab517cf7269b6ab243e0d7a101940980b658f88cb722e13748f802ad4`.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981), 777–815, §4, (4.1), printed p. 805 (PDF p. 30): the limit `1`
  of the normalized self-pair series of `t` used in steps 1 and 7. Registered
  `jacquet-shalika-1981-euler-ii`.

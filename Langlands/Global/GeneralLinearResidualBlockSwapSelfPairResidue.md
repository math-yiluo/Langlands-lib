# Residue of the block-swap integral at the pole of a contragredient pair

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global intertwining operator for the interchange of two cuspidal blocks is written
as `M = r N`. For two blocks the scalar is

    r(s) = Λ(s) / (Λ(s + 1) ε(s)),

and `N`, the product of the local normalized operators, is holomorphic on `Re s ≥ 0`
(Proposition I.10, p. 639). For `Λ(s) = Λ(s, π × π')` with `π'` contragredient to `π`, `Λ` has
a simple pole at `s = 1`, and `Λ(2)` and `ε(1)` are finite and nonzero. So `r` has a simple pole
at `1` with nonzero residue `c`, and the residue of `M` at `1` is `c N(1)`. A pole of `M` at `1`
therefore exists exactly when the normalized operator `N(1)` is nonzero, and the residue is a
nonzero multiple of `N(1)`. This links the residues of Eisenstein series at the Speh point
`s = 1` to the normalized operators at that point (MW89 §I.11 and §III).

This module proves this for the interchange of the two blocks of `GL_{r+1} × GL_{t+1}` inside
`GL_{r+t+2}` on the line `z λ₁`. The normalization `M / r` and its holomorphy on `0 ≤ Re z` are
those of the module `GeneralLinearResidualBlockSwapStandardCompletedHolomorphy`. That module, and
the main theorem here, take the local holomorphy of the normalized operators
(MW89 Proposition I.10) as the hypothesis `BlockSwapLocalHolomorphyInputs`. The pole of `Λ`
comes from the Library theorem `cuspidalPairPole`. The value `Λ(2) ≠ 0` comes from
`completedPair_analyticAt_and_ne_zero_of_one_lt_re`.

## Setting

As in `GeneralLinearResidualBlockSwapStandardCompletedHolomorphy`: `F` is a number field with
compact adele quotient. `T`, `T'` are cuspidal realizations of `GL_{r+1}` and `GL_{t+1}`. `D`,
`P₂`, `Dd` are spectral presentations of `T`, `T'` and `dualRealization T'`. `S` is a finite set
of finite places, `φ` is a section, and `μS`, `μ` are measures. `N = r + t + 2`.

For `Λ E : ℂ → ℂ`, `rankOneNormalizingScalar Λ E` (module `GeneralLinearResidualRankOneSign`) is
the meromorphic normal form of `s ↦ Λ s / (Λ (s + 1) * E s)`.
`blockSwapCompletedNormalizedValue M Λ E z` (module
`GeneralLinearResidualBlockSwapCompletedGlobalNormalization`) is
`M z / rankOneNormalizingScalar Λ E z`. `standardBlockSwapCompletedNormalizedValue e S dR dC aR
aC M Λ` (module `GeneralLinearResidualBlockSwapStandardCompletedNormalization`) is this quotient
with `E` the epsilon product `completedPairEpsilonProduct` of the pair blocks `dR`, `dC`.

## Definition: residue in the sense of a limit

```lean
def HasResidueAt (f : ℂ → ℂ) (z₀ w : ℂ) : Prop :=
  Filter.Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 w)
```

`HasResidueAt f z₀ w` says that `(z − z₀) f(z) → w` as `z → z₀` with `z ≠ z₀`. For `f`
meromorphic at `z₀` this holds exactly when `f` has order at least `−1` at `z₀` and the
coefficient of `(z − z₀)⁻¹` in its Laurent expansion is `w`. So it states that `f` has at most a
simple pole at `z₀`, with residue `w`. The value `w = 0` is allowed, and then `f` has a removable
singularity at `z₀`.

## Order of the normalizing scalar

```lean
theorem meromorphicOrderAt_rankOneNormalizingScalar {Λ E : ℂ → ℂ} (hΛm : Meromorphic Λ)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0) (z₀ : ℂ) :
    meromorphicOrderAt (rankOneNormalizingScalar Λ E) z₀ =
      meromorphicOrderAt Λ z₀ - meromorphicOrderAt Λ (z₀ + 1)
```

**Proof.** `s ↦ Λ (s + 1)` is meromorphic, and `E` is analytic and nonzero, of order `0`. By
Mathlib's rules for the order of quotients and products (`meromorphicOrderAt_div`,
`meromorphicOrderAt_mul`) and the translation rule
`meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt`, the quotient
`Λ s / (Λ (s + 1) * E s)` has order `ord_{z₀} Λ − ord_{z₀+1} Λ`. Its normal form agrees with it
near `z₀`, off `z₀`, so it has the same order.

## Residue at a simple pole of the normalizing scalar

```lean
theorem exists_tendsto_sub_one_mul_of_eventuallyEq_analyticAt {Λ E M : ℂ → ℂ}
    (hΛm : Meromorphic Λ) (h1 : meromorphicOrderAt Λ 1 = ((-1 : ℤ) : WithTop ℤ))
    (h2 : meromorphicOrderAt Λ 2 = 0) (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 1)
    (hEq : blockSwapCompletedNormalizedValue M Λ E =ᶠ[𝓝[≠] (1 : ℂ)] G) :
    ∃ c : ℂ, c ≠ 0 ∧ HasResidueAt M 1 (c * G 1)
```

Let `Λ` be meromorphic with a simple pole at `1` and order `0` at `2`. Let `E` be entire and
nowhere zero. Suppose `M / r` agrees near `1`, off `1`, with a function `G` analytic at `1`.
Then `(z − 1) M(z) → c G(1)` as `z → 1` with `z ≠ 1`, for some `c ≠ 0`: `M` has residue
`c G(1)` at `1` in the sense of `HasResidueAt`.

**Proof.** By the previous theorem `r` has order `−1 − 0 = −1` at `1`. By Mathlib's
`meromorphicOrderAt_eq_int_iff`, `r(z) = (z − 1)⁻¹ g(z)` near `1`, off `1`, with `g` analytic
at `1` and `g(1) ≠ 0`. Take `c = g(1)`. Near `1`, off `1`, `g` and hence `r` are nonzero, so
`M = r G` there, and `(z − 1) M(z) = g(z) G(z)`. The right side is continuous at `1` with value
`g(1) G(1)`.

## Main theorem

```lean
theorem blockSwapIntegral_residue_at_one
    (hloc : BlockSwapLocalHolomorphyInputs.{u})
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (hT' : HasUnitaryCentralCharacter (dualRealization T'))
    ... :
    ∃ (bR bR' ...) ..., ... ∧
      ∀ {Λ L : ℂ → ℂ}, Meromorphic Λ →
        (FinitePairLChoice.ofFactorChoice e).IsCompletedLFunction
          (archimedeanPairProduct bR esR bC esC) Λ →
        IsPartialPairLFunction D P₂ hD hP₂ L →
        ∃ ..., ∃ κ₀ : ℝ≥0, κ₀ ≠ 0 ∧ ∃ σ : ℝ, ∀ g ∈ standardCompactPoints F N,
          ∃ ... (M : ℂ → ℂ),
            Meromorphic M ∧
            (∀ z : ℂ, σ < z.re → M z = blockSwapStandardIntegral F r t
              (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) ∧
            MeromorphicEq (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ)
              (fun z => ((κ₀ : ℝ) : ℂ) * blockSwapGlobalNormalizedValue ...) ∧
            HasRemovableSingularitiesOnClosedRightHalfPlane
              (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) ∧
            ((∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
                (hrt ▸ T.realization) T'.realization) →
              ∃ c : ℂ, c ≠ 0 ∧ HasResidueAt M 1 (c * toMeromorphicNFOn
                (standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ) Set.univ 1))
```

The elided parts are, verbatim, the hypotheses and the conclusion of
`blockSwapCompletedNormalizedValue_removableSingularities_standard`, with one change in the
hypotheses. That theorem assumes that `T` has unitary central character. Here `T` and `T'` are
assumed trivial on the split components of their centres (`IsTrivialOnSplitCentre`), as needed
for the pole profile of the completed pair L-function. The Lean file states everything in full.

The new last conjunct concerns the contragredient case, when `r = t` and `T` realizes the
contragredient of `T'`. Then the block-swap integral `M`, continued from `σ < Re z`, satisfies
`(z − 1) M(z) → c · ñ(1)` with `c ≠ 0`, where `ñ` is the normal form of the completed
normalization `M / r`. By the `MeromorphicEq` conjunct, `ñ` is also the normal form of
`κ₀` times the global normalized value, the product of the normalized local operators. The
`HasRemovableSingularitiesOnClosedRightHalfPlane` conjunct makes `ñ` analytic at `1`. So `M` has
at most a simple pole at `1`, with residue `c ñ(1)`. It has a pole there exactly when `ñ(1) ≠ 0`.

**Proof.**

1. `T` has unitary central character by `cuspidalSplitCentreUnitaryCentralCharacter`. Apply
   `blockSwapCompletedNormalizedValue_removableSingularities_standard` and pass all of its
   data through. It remains to prove the last conjunct for given `Λ`, `g`, `M`, assuming the
   contragredient condition.
2. `cuspidalPairPole`, applied to the finite L-data `FinitePairLChoice.ofFactorChoice e` and the
   place parameters `bR`, `esR`, `bC`, `esC`, gives a completed L-function `Λ₀` with
   `HasSimplePoleProfile Λ₀ cond` for the same archimedean product.
3. `Λ` and `Λ₀` are completed L-functions for the same finite L-data and the same archimedean
   product. So they agree on a right half-plane, where both are the archimedean product times the
   unique value of the convergent Euler product. Both are meromorphic. By
   `FunctionalEquationComparison.eq_on_halfplane_meromorphicEq` they agree near every point, off
   the point, and so they have the same meromorphic orders.
4. Under the contragredient condition the pole profile gives `ord_1 Λ₀ < 0` and
   `ord_1 Λ₀ ≥ −1`, so `ord_1 Λ = −1`. By `completedPair_analyticAt_and_ne_zero_of_one_lt_re`,
   `Λ₀` is analytic and nonzero at `2`, so `ord_2 Λ = 0`.
5. The removable singularities at `1` give `G` analytic at `1` with `M / r = G` near `1`, off
   `1`. The normal form of the meromorphic function `M / r` is then analytic at `1` with value
   `G(1)`. The epsilon product `E` is entire and nowhere zero by
   `analyticAt_and_ne_zero_completedPairEpsilonProduct`.
6. `exists_tendsto_sub_one_mul_of_eventuallyEq_analyticAt` gives the limit.

The theorem needs `maxHeartbeats 16000000` and `maxRecDepth 4096`, as the theorem of step 1
does, whose statement it restates.

## References

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  605–674: §III.1, p. 650 (the factorization `M = r N`), and Proposition I.10, p. 639
  (holomorphy of the normalized local operators).

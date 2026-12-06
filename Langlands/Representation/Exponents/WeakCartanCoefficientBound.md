# Subexponential Cartan coefficient bounds from weak Jacquet exponent bounds

This module, in the namespace `Langlands.WeakCartanBound`, proves a coefficient bound on the
normalized Cartan chamber of `GL_n(F)`, `F` a `p`-adic field with topological data `T`, for
admissible representations whose normalized Jacquet exponents satisfy the *weak* bounds that
characterize temperedness:

```text
theorem exists_coefficient_bound (hn : 0 < n) (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) :
    IsAdmissible ρ → WeakExponentHypothesis T ρ →
    ∀ (v : V) (ℓ : SmoothDual ρ) {R : ℝ}, 1 < R →
      ∃ C : ℝ, 0 < C ∧
        ∀ lam, CartanQuotient.Normalized lam →
          ∀ k₁ ∈ CartanQuotient.maximalCompact T n, ∀ k₂ ∈ CartanQuotient.maximalCompact T n,
            ‖ℓ.1 (ρ (k₁ * CartanQuotient.representative T lam * k₂) v)‖ ≤
              C * Real.sqrt (CartanQuotient.delta T lam) *
                Real.rpow R (CartanQuotient.height lam - 1)
```

Here `CartanQuotient.delta T lam = q^(-∑_{i<j}(λ_i - λ_j))` is the modulus of the positive Borel
at the Cartan representative `ϖ^λ`, and `height lam = 1 + ∑_i |λ_i|`. So the coefficient divided
by the square root of the modulus is bounded by `C R^(height - 1)`, an exponential in the height
whose rate `log R > 0` can be chosen arbitrarily small. For a fixed `R > 1` this factor grows
exponentially; only the freedom to take `R` close to `1` makes the normalized coefficient
subexponential. The constant `C` depends on `v`, `ℓ` and `R`.

## The hypothesis

`WeakExponentHypothesis T ρ` is, verbatim, the right-hand side of the tempered exponent criterion
`GLTemperedExponentCriterionStatement`: for every block shape `B`, every character `χ` with
`T.IsJacquetExponent B ρ χ`, and every block scalar `a` with monotone normalized absolute values,
`‖χ a‖ ≤ 1`. For an admissible representation of positive rank on which the scalars act by a
character, the Library theorem `glTemperedExponentCriterion` shows that this hypothesis is
equivalent to temperedness.

## Relation to the strict bound

The Library module `StrictCartanCoefficientBoundProof` proves `glStrictCartanCoefficientBound`:
under the *strict* exponent bounds (`‖χ a‖ < 1` whenever `a` has two distinct absolute values),
coefficients are bounded by `C * sqrt (delta lam) * r^(height lam - 1)` with some `r < 1`. The
present module follows the same proof and reuses its lemmas (namespace `StrictCartanBound`); the
only change is that a weak eigenvalue bound is turned into a growth rate `R > 1` chosen in
advance, instead of a strict one turned into a rate `r < 1` found by a limit argument. That
Markdown page describes the common steps in detail; the steps here are:

1. `norm_eigenvalue_le_sqrt_leviModulus` repeats the proof of
   `StrictCartanBound.norm_eigenvalue_lt_sqrt_leviModulus` with the weak hypothesis. Let `K` be
   compact open with the block Iwahori factorization for `B`, let `a` be strictly contracting and
   let `x ∈ V^K` be nonzero with `compressedAction (blockScalar a) x = μ • x`. For `μ ≠ 0` the
   class of `x` in the Jacquet module is nonzero (`Jacquet.blockPowerKernel_eq_jacquetKernel`),
   it is an eigenvector of the normalized split-centre action with eigenvalue
   `sqrt(δ(a))⁻¹ μ`, and a common eigenvector of the split centre in the finite-dimensional
   fixed space (`EndomorphismBound.exists_common_eigenvector`,
   `EndomorphismBound.exists_character_of_forall_eigen`) yields a Jacquet exponent `χ` with
   `χ a = sqrt(δ(a))⁻¹ μ`. Strict contraction gives monotone absolute values, and the weak
   hypothesis gives `‖μ‖ ≤ sqrt (leviModulus B (blockScalarLevi a))`. No condition of two
   distinct absolute values is needed.
2. `norm_eigenvalue_fund_le` specializes step 1 to the two-block shape and the fundamental
   coweight `fund n k = diag(ϖ I_k, I_(n-k))`, `0 < k < n`, with the Library lemmas
   `twoBlock_blockScalar`, `twoBlock_isStrictlyContracting`, `twoBlock_leviModulus` and
   `delta_fund`: every eigenvalue of the compression of `representative T (fund n k)` has norm at
   most `sqrt (delta T (fund n k))`.
3. `exists_constants`: given `R > 1`, the radius `sqrt (delta (fund n (t+1))) * R^(t+1)` is
   strictly larger than every eigenvalue bound of step 2, so `StrictCartanBound.exists_pow_constants`
   (the Gelfand-type power bound `EndomorphismBound.exists_endNorm_pow_le` applied to finitely many
   endomorphisms) gives constants `c t ≥ 0` with
   `endNorm (Q_t ^ j) ≤ c t * (sqrt (delta (fund n (t+1))) * R^(t+1))^j` for all `j`, where `Q_t`
   is the compression of `representative T (fund n (t+1))`.
4. `endNorm_compressedAction_le`: a normalized tuple is `∑_t gap lam t • fund n (t+1)`
   (`normalized_eq_sum`), compression is multiplicative along antitone sums
   (`endNorm_sum_fund_le`), and the identities `sqrt_delta_eq` and `rpow_height_eq` of the strict
   proof turn the product of the radii into `sqrt (delta lam) * R^(height lam - 1)`. Hence
   `endNorm (compress (rep lam)) ≤ E₀ * (sqrt (delta lam) * R^(height lam - 1))` with
   `E₀ = endNorm (compress (rep 0)) * ∏_t c t`.
5. `exists_coefficient_bound` is the final assembly of `glStrictCartanCoefficientBound`: the
   orbits of `v` and `ℓ` under the open compact `maximalCompact T n` are finite
   (`Compact.finite_orbit_of_smooth`, `isSmooth_smoothContragredient`); inside the intersection of
   their stabilizers, `BlockShape.exists_compactOpenSubgroup_forall_hasBlockIwahoriFactorization`
   gives one compact open `K` with every block Iwahori factorization; `dual_apply_eq_compressedAction`
   and `smoothDual_apply_mul` reduce each coefficient `ℓ(ρ(k₁ ϖ^λ k₂) v)` to a pairing of an orbit
   functional with the compression applied to an orbit vector; and
   `EndomorphismBound.exists_apply_le_endNorm` bounds those finitely many pairings by `endNorm`.
   The constant is `C = M * E₀ + 1`, with `M` the sum of the pairing constants.

## Relation to the literature

Bounds of this shape for tempered representations go back to Harish-Chandra's characterization
of tempered representations by the growth of their matrix coefficients, and to Casselman's
treatment of matrix-coefficient asymptotics through Jacquet modules (W. Casselman, *Introduction
to the theory of admissible representations of p-adic reductive groups*, 1995 draft, Chapter 4).
The implemented proof does not follow the asymptotic-expansion argument: like the strict bound, it works on
the finite-dimensional space of `K`-fixed vectors through the Library's compressed action, so the
only spectral input is finitely many eigenvalues of finitely many endomorphisms. The bound proved
here, with an arbitrary `R > 1` instead of a polynomial in the height, is enough for the
integrability arguments it is used for.

## Dependencies

The only import is `Langlands.Representation.Exponents.StrictCartanCoefficientBoundProof`, which
supplies the `StrictCartanBound` lemmas named above and, through its imports, the Jacquet,
compact-averaging and `EndomorphismBound` results. The tempered exponent criterion is not
imported here; `WeakExponentHypothesis` is stated directly.

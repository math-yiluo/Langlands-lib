# Poles of the block-swap integral on the closed right half-plane

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global intertwining operator `M(w, λ)` for the interchange of two cuspidal blocks is
written as `r(w, λ) N(w, λ)`. For two blocks the scalar is the quotient of completed
Rankin–Selberg L-functions and an epsilon factor,

    r(s) = Λ(s) / (Λ(s + 1) ε(s)),

and `N` is the product of the local normalized operators, holomorphic on `Re s ≥ 0` by
Proposition I.10 (p. 639). The poles of `M` on `Re s ≥ 0` are therefore among the poles of
`r` there:

- `Λ(s + 1)` has no zero on `Re s ≥ 0`. For `Re(s + 1) > 1` the Euler product converges, and on
  `Re(s + 1) = 1` this is the nonvanishing theorem of Jacquet–Shalika.
- For `Λ(s) = Λ(s, π × π')`, the poles of `Λ` are at most simple poles at `s = 0` and `s = 1`,
  and they occur only when `π'` is the contragredient of `π`. At `s = 0` the pole of `Λ(s)` is
  cancelled by the pole of `Λ(s + 1)` at `s + 1 = 1`.

So `M` is holomorphic on `Re s ≥ 0` except for at most a simple pole at `s = 1`, and that pole
only occurs in the contragredient case. This is the source of the residues at `s = 1` used in
MW89 §II–III.

This module proves this for the interchange of the two blocks of `GL_{r+1} × GL_{t+1}` inside
`GL_{r+t+2}` on the line `z λ₁`. Holomorphy of `M / r` on `0 ≤ Re z` is the conclusion
`HasRemovableSingularitiesOnClosedRightHalfPlane` of the module
`GeneralLinearResidualBlockSwapStandardCompletedHolomorphy`. That module takes the local
holomorphy of the normalized operators (MW89 Proposition I.10) as the hypothesis
`BlockSwapLocalHolomorphyInputs`, and so does the main theorem here. The pole profile and the
boundary nonvanishing of the completed pair L-function come from the Library theorems
`cuspidalPairPole`, `completedPair_analyticAt_and_ne_zero_of_one_lt_re` and
`completedPair_meromorphicOrderAt_nonpos_on_one_line`.

All statements are about the meromorphic order `meromorphicOrderAt`. The functions are defined
pointwise, and at isolated points their values may be junk values. The order ignores these.

## Setting

`F` is a number field with compact adele quotient, and `T`, `T'` are cuspidal realizations of
`GL_{r+1}` and `GL_{t+1}`. `D`, `Dd`, `P₂` and the remaining presentations, the finite set `S`
of places, the section `φ`, and the measures `μS`, `μ` are as in
`blockSwapCompletedNormalizedValue_removableSingularities_standard`
(module `GeneralLinearResidualBlockSwapStandardCompletedHolomorphy`). `N = r + t + 2`.

For functions `M Λ E : ℂ → ℂ`, `rankOneNormalizingScalar Λ E` (module
`GeneralLinearResidualRankOneSign`) is the meromorphic normal form of
`s ↦ Λ s / (Λ (s + 1) * E s)`. `blockSwapCompletedNormalizedValue M Λ E z` (module
`GeneralLinearResidualBlockSwapCompletedGlobalNormalization`) is
`M z / rankOneNormalizingScalar Λ E z`.

`HasSimplePoleProfile Λ cond` (module `Factors/CuspidalPairPoleStatement`) says: `Λ` is
holomorphic off `{0, 1}`; at `0` and `1` it is meromorphic of order at least `-1`, and its order
there is negative exactly when `cond` holds.

## Definition: `HasRightHalfPlanePoleProfile`

```lean
def HasRightHalfPlanePoleProfile (M : ℂ → ℂ) (cond : Prop) : Prop :=
  (∀ z₀ : ℂ, 0 ≤ z₀.re → z₀ ≠ 1 → 0 ≤ meromorphicOrderAt M z₀) ∧
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt M 1 ∧ (meromorphicOrderAt M 1 < 0 → cond)
```

`M` has nonnegative order at every point `z₀` of the closed right half-plane `0 ≤ Re z₀` other
than `1`. At `1` its order is at least `-1`, so `M` has at most a simple pole there, and a pole
at `1` (negative order) only occurs if `cond` holds. For a meromorphic `M`, nonnegative order at
`z₀` means that `M` agrees near `z₀`, off `z₀`, with a function analytic at `z₀`.

## Order of `M` from removable singularities of `M / r`

```lean
theorem meromorphicOrderAt_sub_le_of_eventuallyEq_analyticAt {Λ E M : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond)
    (hfin : ∀ z : ℂ, meromorphicOrderAt Λ z ≠ ⊤)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    {z₀ : ℂ} {G : ℂ → ℂ} (hG : AnalyticAt ℂ G z₀)
    (hEq : blockSwapCompletedNormalizedValue M Λ E =ᶠ[𝓝[≠] z₀] G) :
    meromorphicOrderAt Λ z₀ - meromorphicOrderAt Λ (z₀ + 1) ≤ meromorphicOrderAt M z₀
```

If `M / r` agrees near `z₀`, off `z₀`, with a function `G` analytic at `z₀`, then the order of
`M` at `z₀` is at least the order `ord_{z₀} Λ − ord_{z₀+1} Λ` of `r`.

**Proof.** `Λ` is meromorphic (from the pole profile), so is `s ↦ Λ (s + 1)`, and `E` is
analytic and nonzero, of order `0`. The order of `Λ s / (Λ (s + 1) * E s)` at `z₀` is
`ord_{z₀} Λ − ord_{z₀+1} Λ`, by the rules for the order of products and quotients and the
translation rule `meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt`. The normal form
`r` agrees with this quotient off `z₀` near `z₀`, so it has the same order. This order is
finite, since both orders of `Λ` are, so `r` is nonzero near `z₀` off `z₀`. There
`M = r · G` follows from `M / r = G`. Hence `ord M = ord r + ord G ≥ ord r`, as
`ord G ≥ 0` for analytic `G`.

## Generic pole profile

```lean
theorem blockSwap_hasRightHalfPlanePoleProfile {Λ E M : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond)
    (hnz : ∀ s : ℂ, 1 ≤ s.re → meromorphicOrderAt Λ s ≤ 0)
    (hE : ∀ s : ℂ, AnalyticAt ℂ E s ∧ E s ≠ 0)
    (hrem : HasRemovableSingularitiesOnClosedRightHalfPlane
      (blockSwapCompletedNormalizedValue M Λ E)) :
    HasRightHalfPlanePoleProfile M cond
```

Let `Λ` have the simple pole profile for `cond` and nonpositive order on `1 ≤ Re s` (no zeros
there), let `E` be entire and nowhere zero, and let `M / r` have only removable singularities on
`0 ≤ Re z`. Then `M` has the pole profile on the closed right half-plane for the same condition
`cond`.

**Proof.** The order of `Λ` at `2` is at most `0`, hence finite. `Λ` is meromorphic on the
connected plane, so by `MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected` its order is
finite everywhere. Let `0 ≤ Re z₀` and write `m = ord_{z₀} Λ` and `n = ord_{z₀+1} Λ`, which are
integers. Since `Re(z₀ + 1) ≥ 1`, `n ≤ 0`, and the previous theorem gives `m − n ≤ ord_{z₀} M`.
The private lemma `int_of_poleProfile` turns the pole profile at `0` and `1` into
`-1 ≤ m` and `m < 0 ↔ cond` for the integer order `m`.

- `z₀ ∉ {0, 1}`: `Λ` is analytic at `z₀`, so `m ≥ 0`, and `m − n ≥ 0`.
- `z₀ = 0`: `z₀ + 1 = 1`. If `cond` holds, both orders are `-1`; otherwise both are
  nonnegative and `n ≤ 0` forces `n = 0`. In both cases `m − n ≥ 0`. This is the cancellation of
  the pole of `Λ(s)` at `0` against the pole of `Λ(s + 1)`.
- `z₀ = 1`: `m ≥ -1` and `n ≤ 0` give `ord_1 M ≥ m − n ≥ -1`. If `ord_1 M < 0`, then
  `m − n < 0`, so `m < 0`, and the pole profile gives `cond`.

## Normal form at points of nonnegative order

```lean
theorem analyticAt_toMeromorphicNFOn_of_meromorphicOrderAt_nonneg {M : ℂ → ℂ} (hM : Meromorphic M)
    {z₀ : ℂ} (h : 0 ≤ meromorphicOrderAt M z₀) :
    AnalyticAt ℂ (toMeromorphicNFOn M Set.univ) z₀
```

If a meromorphic `M` has nonnegative order at `z₀`, its meromorphic normal form on the plane is
analytic at `z₀`. This is Mathlib's
`MeromorphicAt.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt`, transported along
`toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds`. With the main theorem it gives an
analytic representative of the block-swap integral at every point of `0 ≤ Re z` other than `1`.

## Main theorem

```lean
theorem blockSwapIntegral_hasRightHalfPlanePoleProfile
    (hloc : BlockSwapLocalHolomorphyInputs.{u})
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    (hT' : HasUnitaryCentralCharacter (dualRealization T'))
    {h : HasIrreducibleAdmissibleComponents D} {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd} {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F)) (hD : D.exceptional ⊆ S) (hP₂ : P₂.exceptional ⊆ S)
    (hDd : Dd.exceptional ⊆ S)
    (hI : ∀ v : S, (Dd.localComponent v.1).IsIrreducible)
    (hA : ∀ v : S, (Dd.localComponent v.1).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (hπ₁ : ...) (hπ₁simple : ...) (hπ₂ : ...) (hπ₂simple : ...)
    (μS : ∀ v : S, Measure (Rect v.1)) [∀ v, (μS v).IsAddHaarMeasure] (hμS : ...)
    (μ : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (aR : RP → ℝˣ) (aC : CP → ℂˣ) :
    ∃ σ : ℝ, ∀ g ∈ standardCompactPoints F N, ∃ M : ℂ → ℂ, Meromorphic M ∧
      (∀ z : ℂ, σ < z.re → M z = blockSwapStandardIntegral F r t
        (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g) ∧
      HasRightHalfPlanePoleProfile M
        (∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
          (hrt ▸ T.realization) T'.realization)
```

The elided hypotheses `hπ₁`, `hπ₁simple`, `hπ₂`, `hπ₂simple` and `hμS` are those of
`blockSwapCompletedNormalizedValue_removableSingularities_standard` (admissibility and
irreducibility of the local factors at the places of `S`, and the identification of `μS` with
the rectangular measures). The Lean file states them in full.

Let `T`, `T'` be trivial on the split components of their centres, let `dualRealization T'`
have unitary central character, and assume the local holomorphy inputs. Then there is `σ` such
that for every standard compact point `g` the block-swap integral of `φ` at `g` on the line
`z λ₁`, which converges for `σ < Re z`, continues to a meromorphic `M` on the plane. This `M`
is holomorphic on `0 ≤ Re z` except at `z = 1`, where it has at most a simple pole. A pole at
`1` only occurs if `r = t` and `T` realizes the contragredient of `T'`.

**Proof.**

1. `T` has unitary central character, by `cuspidalSplitCentreUnitaryCentralCharacter`.
2. `blockSwapCompletedNormalizedValue_removableSingularities_standard` gives the archimedean
   place parameters `bR`, `bC` of `T`, the pair blocks `dR`, `dC`, and, for every meromorphic
   completed L-function `Λ` of the pair and every partial L-function `L`, a `σ` and for each
   `g` a meromorphic `M`. This `M` equals the block-swap integral on `σ < Re z`, and
   `M / r` has removable singularities on `0 ≤ Re z`, where `r = rankOneNormalizingScalar Λ E`
   with `E` the product of epsilon factors `completedPairEpsilonProduct` of the pair blocks.
3. `cuspidalPairPole`, applied to the finite L-data `FinitePairLChoice.ofFactorChoice e` and
   the place parameters from step 2, gives the completed L-function `Λ` with
   `HasSimplePoleProfile Λ cond`, where `cond` is the contragredient condition of the
   conclusion. `cuspidalPairBoundaryNonvanishing` gives a partial L-function `L`.
4. `Λ` has nonpositive order on `1 ≤ Re s`. For `1 < Re s`,
   `completedPair_analyticAt_and_ne_zero_of_one_lt_re` gives analyticity and nonvanishing,
   hence order `0`. For `Re s = 1`, write `s = 1 + (Im s) i` and apply
   `completedPair_meromorphicOrderAt_nonpos_on_one_line` (Jacquet–Shalika).
5. `E` is analytic and nowhere zero by `analyticAt_and_ne_zero_completedPairEpsilonProduct`.
6. `blockSwap_hasRightHalfPlanePoleProfile` with steps 3–5 and the removable singularities of
   step 2 gives the pole profile of `M`.

The theorem needs `maxHeartbeats 16000000` and `maxRecDepth 4096`, as the theorem of step 2
does, whose statement it restates.

## References

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  605–674: §III.1, p. 650 (the factorization `M = r N`), and Proposition I.10, p. 639
  (holomorphy of the normalized local operators).
- H. Jacquet and J. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), Theorem (5.3) (nonvanishing on `Re s = 1`),
  as formalized in the Library modules `Factors/CuspidalPairCompletedRightNonvanishing` and
  `Factors/CuspidalPairCompletedRightStripNonvanishing`.

# Poles of the block-swap integral at adelic points integral outside `S`

The setting is that of `GeneralLinearResidualBlockSwapRightHalfPlanePoles`. Cuspidal
realizations `T` of \(\mathrm{GL}_{r+1}\) and `T'` of \(\mathrm{GL}_{t+1}\) give, for a
section \(\varphi\) spherical outside a finite set \(S\) of finite places, the block-swap
intertwining integral

\[
M(z) = \texttt{blockSwapStandardIntegral}\;F\;r\;t\;(\texttt{blockSwapSchemeSection}\;F\;r\;t\;\varphi)\;(z\lambda_1)\;g
\]

on the line \(z\lambda_1\) (`lineParameter F r t`), at an adelic point \(g\) of
\(\mathrm{GL}_{r+t+2}\). The Library's results on the completed normalization of \(M\), its
holomorphy, its poles on \(0\le\operatorname{Re} z\) and its residue at \(z=1\) are stated for
\(g\) in the standard maximal compact subgroup (`standardCompactPoints`). This module proves
them for every adelic point \(g\) integral outside \(S\), that is with
`IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g)`, where
\(N=r+t+2\). Points of the standard compact subgroup are integral outside every \(S\)
(`isIntegralOutside_of_mem_standardCompact`), so these results contain the standard-compact
ones.

This is the analytic input of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS 22 (1989), §III.1, for a maximal parabolic subgroup with two cuspidal blocks. The
convergence and meromorphic continuation of intertwining integrals at every point of
\(G(\mathbb A)\) is part of Bernstein–Lapid, *On the meromorphic continuation of Eisenstein
series*, JAMS 37 (2024), Theorem 2.3.

## Continuations of the block-swap integral

```lean
def IsBlockSwapLineContinuationAt (φ : AdelicGL F N → ℂ) (σ : ℝ) (g : AdelicGroupPoints F GLG)
    (M : ℂ → ℂ) : Prop :=
  Meromorphic M ∧ ∀ z : ℂ, σ < z.re →
    M z = blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
      (z • lineParameter F r t) g
```

with explicit arguments `F r t` before `φ`. The function \(M\) is meromorphic on \(\mathbb C\)
and equals the block-swap integral of \(\varphi\) at \(z\lambda_1\) and \(g\) on the half-plane
\(\sigma<\operatorname{Re} z\).

- `IsBlockSwapLineContinuationAt.meromorphicEq`: two continuations at the same \(g\), with
  possibly different \(\sigma,\sigma'\), agree as meromorphic germs at every point
  (`FunctionalEquationComparison.MeromorphicEq`). They agree on
  \(\max(\sigma,\sigma')<\operatorname{Re} z\), and the identity theorem
  `FunctionalEquationComparison.eq_on_halfplane_meromorphicEq` extends this.
- `HasRightHalfPlanePoleProfile.of_meromorphicEq`: the pole profile
  `HasRightHalfPlanePoleProfile M cond` depends only on the meromorphic germs of \(M\), since
  orders of meromorphic functions only depend on punctured germs (`meromorphicOrderAt_congr`).
- `HasResidueAt.congr`: `HasResidueAt f z₀ w` depends only on the germ of \(f\) on a punctured
  neighbourhood of \(z_0\).
- `IsBlockSwapLineContinuationAt.hasRightHalfPlanePoleProfile_iff` and
  `IsBlockSwapLineContinuationAt.hasResidueAt_iff`: two continuations at the same \(g\) have the
  same pole profile and the same residues.

## The chain at points integral outside `S`

Each theorem below has the hypotheses of the standard-compact theorem named with it, and its
conclusion with

```lean
∀ g : AdelicGroupPoints F GLG, IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g) → …
```

in place of `∀ g ∈ standardCompactPoints F N, …`. In particular \(S\) is the finite set of the
hypotheses, outside which `D`, `P₂`, `Dd` are unramified and \(\varphi\) is spherical.

| Theorem | Standard-compact version |
|---|---|
| `blockSwapCompletedNormalizedValue_meromorphicEq_of_isIntegralOutside` | `blockSwapCompletedNormalizedValue_meromorphicEq` |
| `blockSwapCompletedNormalizedValue_meromorphicEq_standard_of_isIntegralOutside` | `blockSwapCompletedNormalizedValue_meromorphicEq_standard` |
| `blockSwapCompletedNormalizedValue_removableSingularities_standard_of_isIntegralOutside` | `blockSwapCompletedNormalizedValue_removableSingularities_standard` |
| `blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside` | `blockSwapIntegral_hasRightHalfPlanePoleProfile` |
| `blockSwapIntegral_residue_at_one_of_isIntegralOutside` | `blockSwapIntegral_residue_at_one` |

1. `blockSwapCompletedNormalizedValue_meromorphicEq_of_isIntegralOutside`: for presentations
   of the archimedean blocks and a completed pair L-function `Λ` there are normalized local
   presentations, constants and \(\sigma\) such that for every \(g\) integral outside \(S\)
   some meromorphic \(M\), equal to the block-swap integral at \(g\) on
   \(\sigma<\operatorname{Re} z\), has completed normalization equal, as meromorphic germs, to a
   nonzero constant times the global normalized value at \(g\).
2. `blockSwapCompletedNormalizedValue_meromorphicEq_standard_of_isIntegralOutside`: the same
   for the standard real and complex pair blocks of the archimedean parameters of `T` and
   `dualRealization T'`, with the completed normalization
   `standardBlockSwapCompletedNormalizedValue`.
3. `blockSwapCompletedNormalizedValue_removableSingularities_standard_of_isIntegralOutside`:
   under the local holomorphy inputs `BlockSwapLocalHolomorphyInputs` and unitary central
   characters, the completed normalization has only removable singularities on
   \(0\le\operatorname{Re} z\).
4. `blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside`: for `T`, `T'` trivial
   on the split components of their centres, there is \(\sigma\) such that for every \(g\)
   integral outside \(S\) some continuation \(M\) on \(\sigma<\operatorname{Re} z\) satisfies
   `HasRightHalfPlanePoleProfile M cond`, where `cond` says that \(r=t\) and `T` realizes the
   contragredient of `T'`: \(M\) is holomorphic on \(0\le\operatorname{Re} z\) off \(z=1\) and
   has at most a simple pole at \(1\), which only occurs under `cond`.
5. `blockSwapIntegral_residue_at_one_of_isIntegralOutside`: the conclusion of 3, with one more
   innermost conjunct: under `cond`, `HasResidueAt M 1 (c * G 1)` for some \(c\neq 0\), where
   \(G\) is the normal form of the completed normalization.

### Proofs

The proofs are those of the standard-compact versions, with two inputs replaced by their
versions at arbitrary adelic points from `GeneralLinearResidualBlockSwapGeneralPoint`:
`exists_integrable_blockSwapTwistedKernel_of_any` (integrability of the twisted kernel at every
\(g\) for \(\sigma<\operatorname{Re} z\)) and `exists_meromorphic_blockSwapStandardIntegral_of_any`
(the meromorphic line continuation at every \(g\)). The factorization
`blockSwapArchimedeanIntegral_eq_omittedScalar_mul` of the block-swap integral already requires
of the point only that its components at the finite places outside \(S\) be integral, and
`IsIntegralOutside` is exactly that condition, so it applies to every \(g\) of the hypothesis.

## Every continuation

```lean
theorem blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isBlockSwapLineContinuationAt …
    ∀ g : AdelicGroupPoints F GLG,
      IsIntegralOutside S (GeneralLinearGroupPoints.adelicHomeomorph F N g) →
      ∀ (σ : ℝ) (M : ℂ → ℂ), IsBlockSwapLineContinuationAt F r t φ σ g M →
      HasRightHalfPlanePoleProfile M
        (∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
          (hrt ▸ T.realization) T'.realization)
```

Under the hypotheses of `blockSwapIntegral_hasRightHalfPlanePoleProfile_of_isIntegralOutside`,
the pole profile holds for every continuation \(M\) at every \(g\) integral outside \(S\), not
only for the one that theorem produces. The proof compares the two continuations by
`IsBlockSwapLineContinuationAt.meromorphicEq` and transfers the profile by
`HasRightHalfPlanePoleProfile.of_meromorphicEq`.

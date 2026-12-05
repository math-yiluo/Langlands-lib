# Complex roots of the Harris CM right-frame polynomial

Module `Langlands.Shimura.Unitary.HarrisCMFrameRoots`, namespace
`Langlands.Shimura.KottwitzDual`.

## Contents

Let `c` be an unramified chart of the group `G` of a second-kind involution `σ` on a central
simple algebra over the CM field `F`, at a rational prime `p`. Let `π` be a smooth
representation of `G(ℚ_p)` over a field `L'`, and let `ι : L̄' → ℂ` be an embedding of an
algebraic closure.

* `positionValue_unitsMap` and `baseChangeParameter_unitsMap`: let `ι : Ω → Ω'` be a field
  embedding carrying a square root `s` of `p` in `Ω` to a square root `s'` in `Ω'`. Then the
  position values `c.positionValue` and the base-change parameter `c.baseChangeParameter` of a
  character `ξ` of the chart torus, computed with `s'` and `ι ∘ ξ`, are the images under `ι` of
  those computed with `s` and `ξ`. This follows from the defining formula, which is a product
  of values of `ξ` and integer powers of the square root.
* `exists_sqrtPrime_unitsMap_eq_complexSqrtPrime`: given a square root `s` of `p` in `Ω` and
  an embedding `ι : Ω → ℂ`, one of `s` and `-s` maps to the positive square root
  `complexSqrtPrime`, since `ι(s)² = p`.
* `roots_map_kottwitzFramePolynomial_harrisCM`, the main theorem. Fix the Harris signature
  charts `C` for Harris's CM-type section `Φ` (`harrisCMSection`), `n = r + 1`, a prime `p`
  unramified in `F` (`IsUnramifiedAt`), `θ : ℂ → ℚ̄_p`, and assume `3 ≤ n` or that `E` has a
  real place other than `C.distinguished`. Let `m` be a local cocharacter whose embedding
  cocharacter is the norm (`normCochar`) of Harris's central weight `harrisCMCentralWeight`
  along the Frobenius permutation, with the local degree (`hm`). Suppose that
  every principal-series parameter `ξ` of `π` (`UnramifiedChart.HasPrincipalSeriesParameter`)
  satisfies:
  - `ι(ξ(c.cocharPoint m)) = z` for one complex number `z`;
  - the complex base-change eigenvalues of `ι ∘ ξ` at the distinguished place
    `v = harrisPlace p θ (Φ C.distinguished)` form the multiset `e`.

  Then for every square root `sq` of `p` in `L̄'` and every right-frame Kottwitz polynomial
  `P` of `π` (`IsKottwitzFramePolynomial θ hΦ C.hodgeFunction … c π sq P`), the complex
  roots of `P` (through `ι` after `L' → L̄'`) are the numbers

  `√p^{f(n-1)} · z⁻¹ · t⁻¹`,  for `t` in `e`,

  where `√p > 0` and `f` is the inertia degree of `v` over `p`.

## Proof

Apply `exists_sqrtPrime_unitsMap_eq_complexSqrtPrime` to `sq` to choose its sign `sq'` with
`ι(sq') = √p`. Since `P` is a right-frame polynomial for `sq`, it is one for `sq'` as
well (`isKottwitzFramePolynomialOver_iff_of_sqrtPrime`,
`Langlands.Shimura.Unitary.KottwitzFrameLiftIndependence`). This gives a principal-series
parameter `ξ` and a Satake parameter `t` with the image of `P` in `L̄'[X]` equal to the
transported Kottwitz polynomial of `t`. For the Harris charts that polynomial is computed by
`kottwitzFramePolynomialOf_harrisCMCharts`
(`Langlands.Shimura.Unitary.KottwitzFrameHarrisCMComparison`): it is
`∏_k (X - c_k)`, where `c_k` is `(sq')^{f(n-1)}` times the inverse of the product
of the cocharacter pairing of `t` and `c.positionValue sq' ξ v k`. The cocharacter
pairing is identified with `ξ(c.cocharPoint m)` by
`harrisBaseWeight_eq_harrisCMCentralWeight`, `localDegree_eq_inertiaDegree_harrisCM`
and `cocharPairing_norm_harrisCMCentralWeight_eq`
(`Langlands.Shimura.Unitary.HarrisCMCentralFrameWeight`). The roots of a product of linear
factors are its constants (`Polynomial.roots_multiset_prod_X_sub_C`). Applying `ι` with
`baseChangeParameter_unitsMap` gives the factors `√p^{f(n-1)} z⁻¹ t⁻¹`, `t` running over
the base-change parameter of `ι ∘ ξ` at `v`, which is `e` by hypothesis.

## Use

The module `Langlands.Shimura.PEL.RightFrame.HarrisClozelGoodPrimeRoots` supplies `z` and `e`
for a local component of a finite part of the similitude group. There `z` comes from the
central character through the imaginary quadratic scalars, and `e` from the spectrum of a
cuspidal representation of `GL_n`.

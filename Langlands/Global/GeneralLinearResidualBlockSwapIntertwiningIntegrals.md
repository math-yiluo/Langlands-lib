# Archimedean intertwining integrals of the block swap for arbitrary Haar measures

The standard intertwining integral of an induced representation is an integral over the
unipotent quotient; it converges absolutely in a chamber and continues meromorphically (Arthur,
*Intertwining operators and residues I. Weighted characters*, J. Funct. Anal. 84 (1989), §1,
(1.1), p. 26, and p. 27). It depends on the Haar measure chosen on the field. In the Library the
integral is the predicate `IsIntertwiningIntegral`, whose measure is the product of one copy of
the field measure on each scalar inversion coordinate. Mœglin–Waldspurger (*Le spectre résiduel
de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1, p. 607) fix the Haar measure self-dual for the additive
character, define the unnormalized operator `M` with it, and set `N = r⁻¹ M`. Accordingly, in a
witness of `IsNormalizedPresentationWith`, `P₀ i` presents the unnormalized operator `M` for the
Haar measure self-dual for `ψ_{a i}`, and `P i` presents the normalized operator `N = r⁻¹ M`. The
global block-swap factorization uses the supplied Haar measures `μ i` at the infinite places.
This module supplies, for those measures, intertwining operators that are given by the
convergent integral on a right half-plane.

## Rescaling the measure

`Langlands.NormalizedIntertwining.Archimedean.IsIntertwiningIntegral.smul_measure hκ hA₀`: let
`F` be `ℝ` or `ℂ` (`RCLike F`), `μ`, `μ₀` additive Haar measures on `F` and `κ : ℝ≥0` with
`μ = κ • μ₀`. If `A₀` is the standard intertwining integral at `s` for `μ₀`
(`IsIntertwiningIntegral μ₀ σ π s A₀`: for every `K`-finite `f` and every `g` the integral
`∫ f(w_σ⁻¹ n(x) g) dx` over the inversion coordinates converges absolutely and equals
`(A₀ f)(g)`), then `κ ^ #inv(σ) • A₀` is the standard intertwining integral at `s` for `μ`,
where `#inv(σ) = Fintype.card (InversionCoordinates B σ)` is the number of inversion
coordinates.

Proof. The product measure over the inversion coordinates scales by `κ ^ #inv(σ)`
(`pi_nnreal_smul`, the product of the constants being `κ ^ #inv(σ)`). Integrability is preserved
by a finite rescaling of the measure (`Integrable.smul_measure_nnreal`), and the integral is
multiplied by `κ ^ #inv(σ)` (`integral_smul_nnreal_measure`), which equals the value of
`κ ^ #inv(σ) • A₀` at `f` and `g`.

## The block swap at the infinite places

Let `F` be a number field, `Index F` the indexed infinite places with completions
`placeField i` (`ℝ` or `ℂ`), and `π i` a pair of blocks of the two-block shape `blockShape r t`
at each `i`. `LocalJacquet.swapBlocks` is the interchange of the two blocks, and
`placeParameter r t s` is the parameter of the two-block height twist, whose two entries differ
by `s` (`placeParameter_sub`).

`archimedeanBlockSwapIntertwiningOperator P₀ κ i s` is, for meromorphic families `P₀ i` of
operators of the interchange of the two blocks of `π i` and reals `κ i ≥ 0`, the operator
`κ i ^ #inv • (P₀ i).value (placeParameter r t s)`, where `#inv` is the number of inversion
coordinates of the interchange.

`exists_isIntertwiningIntegral_archimedeanBlockSwapIntertwiningOperator Sys a hP μ κ hκ`: let
`Sys i` be parameter systems, `a i` units of `placeField i`, and suppose that for every `i`
`IsNormalizedPresentationWith (Sys i) (a i) swapBlocks (π i) (ds i) (P₀ i) (P i)` holds, so that in
particular `P₀ i` presents `M(swapBlocks, π i, ·)` for the self-dual measure
`(Sys i).selfDualMeasure (a i)`. Let `μ i` be additive Haar measures on `placeField i` with
`μ i = κ i • (Sys i).selfDualMeasure (a i)`. Then there is a real `c` such that for every `s`
with `c < Re s` and every `i`, `archimedeanBlockSwapIntertwiningOperator P₀ κ i s` is the
standard intertwining integral at `placeParameter r t s` for `μ i`.

Proof. The unnormalized presentation of `P₀ i` gives `c i` such that `(P₀ i).value s'` is the
intertwining integral for the self-dual measure at every `s'` with `c i < Re(s'_j - s'_k)` for
all inversions `(j, k)`. Take `c = ∑ i |c i|` (`BlockSwapCleared.lt_of_sum_abs_lt` gives
`c i < Re s` when `c < Re s`). The only inversion of the interchange is `(0, 1)`
(`eq_of_mem_permutationInversions_swapBlocks`), and the difference of the entries of
`placeParameter r t s` is `s`, so `placeParameter r t s` lies in the region of convergence; the
rescaling theorem then gives the conclusion for `μ i`.

These operators are the intertwining integrals `A i` required by clause (ii) of
`blockSwapArchimedeanIntegral_normalized`, with the constants `κ i` provided there.

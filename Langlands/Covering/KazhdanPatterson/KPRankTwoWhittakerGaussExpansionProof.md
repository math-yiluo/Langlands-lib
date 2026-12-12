# Proof of Theorem II.3.3: the Gauss sum expansion of the rank-two Whittaker expression

`kpRankTwoWhittakerGaussExpansion` proves `KPRankTwoWhittakerGaussExpansionStatement`, Theorem II.3.3 of Kazhdan–Patterson, *Metaplectic forms* (p. 134), for the rank-two cover with `c = 0`. The conclusion is `HasKPRankTwoWhittakerGaussExpansion`. Write `X = t₀ / t₁`, `P` for the rational power center `kpRationalPowerCenterTorus D₀ 0 σ₀` and `Q` for the rational points `rationalTorus D₀ S σ₀` of the inducing torus. The conclusion has two parts:

- if `X` satisfies the argument condition `IsKPRankTwoGaussArgument ψ 𝔄 X`, then `X` is an `S`-integer and, for every representative family `T`, the finite Whittaker coefficient `Ψ` equals `[U : Uₙ(𝔄)] N(𝔄)⁻¹ |D_K|^{-1/2} W⁻¹` times `kpGaussDirichletSeries hζ ε⁻¹ ψ X φ T χφ`;
- otherwise `Ψ = 0`.

The proof follows the route of Kazhdan–Patterson (pp. 135–140): it evaluates the local integrals, writes each term of the Whittaker expression as an Euler product whose coefficients are Gauss sums, and sums over the fibres of the moduli. The helper modules `KPRankTwoGaussExpansion*` contain these steps. This file combines them.

## Data

The proof first destructures the hypotheses on `ω_*`, on `ω` and `ε`, and on the test family. It then bundles:

- the local data in a `SectionData` (`KPRankTwoGaussExpansionSetting`). The genuineness of `ωStar` comes from the extension property of `ω_*` and the character condition on `ω`. The projections of the unipotent elements `u v x` come from `projection_of_mem_localUnipotent`. The Weyl lifts lie over the Weyl permutation matrix by the test family hypothesis at `v ∈ S` and by `hw₀` outside `S`;
- the arithmetic data `ω`, `χ`, `φ`, `σ(φ)` in an `ArithData` (`KPRankTwoGaussExpansionFibre`), with `σ(φ) > 1` from `σ(φ) > 3/2`.

By definition, `kpRankTwoFiniteWhittakerCoefficient` is `(inverseEulerProduct χ 1)⁻¹` times the sum over `(Fin 2 → Kˣ) ⧸ P` of `theta` at the representatives (`KPRankTwoGaussExpansionTheta`). The proof records this as a definitional equality. The measures `μ v` are additive Haar measures.

At `v ∈ S`, the Jacquet factor of every term is the local weight of `g_v` times the integral of `ψ_v(-x)` over the lattice of order `e_v + ord_v(X)`, with `e_v = idealOrder 𝔄 v` (`jacquetFactor_of_mem_S`, Lemma II.3.4 a)).

## The argument case

`X` is integral outside `S` by `valuation_le_one_of_argument`, so `X ∈ R[S]`.
The proof applies `finiteWhittakerCoefficient_eq_gaussSeries_of_gaussArgument`
from `KPRankTwoGaussMeasuredExpansion` and uses the stated normalization
\(\prod_{v\in S}\mu_v(\mathcal O_v)=|D_K|^{-1/2}\).

## The other case

If the argument condition fails, `exists_of_not_argument` gives a finite place `v`, `a ∈ 𝔄` and `z ∈ 𝒪_v` with `ψ_v(X a z) ≠ 1`. Put `y₀ = X a z`. Then `y₀ t₁ / t₀ = a z`, and `u_v(a z)` lies in the local level (`u_mem_localLevel`). By `jacquetFactor_eq_zero_of_translate`, the Jacquet factor at `v` of every term vanishes. So every infinite product of Jacquet factors is zero, every term `theta` is zero, and `Ψ = 0`.

## Module structure

The helper modules with prefix `KPRankTwoGaussExpansion` are
`LocalAlgebra`, `LocalCover`, `LocalWeight`, `LocalSections`, `WeilTorus`,
`ShellIntegrals`, `PlaceField`, `LocalIntegral`, `WeilLocal`, `ShellSums`,
`ShellValues`, `RootPower`, `Exponent`, `WeilBound`, `Setting`, `PlaceS`,
`GlobalLift`, `GlobalDiag`, `QInvariance`, `Theta`, `Pieces`, `Fibre`,
`Phi`, `Coefficient`, `GoodPlaces`, `Support`, `Euler`, `Moduli`, `FibreSum`,
`Range`, `Sums`, `Assembly`, `Index`, `LFunction`, `Hecke`, `Vanishing`,
`Ideal`, `LocalData` and `PlaceData`. `KPRankTwoGaussMeasuredExpansion`
combines the coefficient calculation with the finite Haar masses.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984): Theorem II.3.3, p. 134 (PDF p. 101); Lemma II.3.4, pp. 135–136; the proof of Theorem II.3.3, pp. 138–140 (PDF pp. 105–107). Literature ID `kazhdan-patterson-1984-metaplectic-forms`. [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

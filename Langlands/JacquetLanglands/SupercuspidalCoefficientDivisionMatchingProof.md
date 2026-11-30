# Matching cutoff coefficients of a supercuspidal Jacquet–Langlands pair

The module `Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingProof` proves the
theorem `Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatching`, whose type is
`SupercuspidalCoefficientDivisionMatchingStatement` (module
`Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingStatement`), with its three
universe parameters free.

In words: let `F` be a nonarchimedean local field of characteristic zero, `D` a finite-dimensional
central division algebra over `F` with its module topology, `n > 0`, `G = GL_n(F)`, `μ` a Haar
measure on `G` and `ν` a Haar measure on `Dˣ`. Let `π` (on `V`) and `τ` (on `W`) form a local
Jacquet–Langlands pair (`IsJacquetLanglandsPair F D n π τ`), with `π` square-integrable and
supercuspidal. Then there is one complex number `c ≠ 0` such that, whenever `ℓ(v) = k(w)`, the
determinant cutoff `f` of the coefficient `g ↦ ℓ(π(g⁻¹) v)` and the function `f' = c · f_D`,
where `f_D` is the reduced-norm cutoff of `x ↦ k(τ(x⁻¹) w)`, satisfy
`HasVanishingConstantTerms f` and `AreMatching μ ν f f'`.

## The constant

The constant is built before the vectors and functionals are chosen.

- `Z_G` and `Z_D` are the centres of `G` and `Dˣ`. The module
  `Langlands.JacquetLanglands.ScalarCenters` identifies both with `Fˣ` as topological groups
  (`splitScalarCenter`, `divisionScalarCenter`). One Haar measure `η` on `Fˣ` is pushed forward
  to Haar measures `η_G` on `Z_G` and `η_D` on `Z_D`.
- `compatibleMeasureExists` (module `Langlands.Analysis.Local.QuotientMeasureExistence`) gives
  quotient measures on `Z_G \ G` and `Z_D \ Dˣ` compatible with `μ / η_G` and `ν / η_D`.
  Inversion carries them to Haar measures `μ_Q` on `G ⧸ Z_G` and `ν_Q` on `Dˣ ⧸ Z_D`
  (`IsCompatible.isHaarMeasure_map_quotientInversion`, module
  `Langlands.Analysis.Local.CentralQuotientOrbitalMeasure`).
- `d > 0` is the formal degree of `π` for `μ_Q` (`exists_isCentralFormalDegree`, module
  `Langlands.BaseChange.CentralQuotientFormalDegree`).
- `Dˣ ⧸ Z_D` is compact (`compactSpace_leftQuotient_divisionUnits`, module
  `Langlands.JacquetLanglands.DivisionUnitCompactQuotient`), so `M = ν_Q(Dˣ ⧸ Z_D)` is positive
  and finite and `ν₁ = M⁻¹ ν_Q` is a right-invariant probability measure.
- `W` is finite-dimensional (`irreducibleDivisionUnitsFiniteDimensional`, module
  `Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof`) and
  nonzero; write `N = dim_ℂ W`.

The rescaling is `c = M⁻¹ · N · d⁻¹ · (−1)^(n−1)`, which is nonzero.

## Constant terms and non-elliptic elements

`hasVanishingConstantTerms_cutoff` (module `Langlands.BaseChange.SupercuspidalCutoffCoefficient`)
gives the vanishing of the constant terms of `f`. `cuspFormOrbitalVanishing` (module
`Langlands.BaseChange.CuspFormOrbitalVanishing`) turns it into the vanishing of the orbital
integrals of `f` at the regular semisimple elements that are not elliptic, the first half of
`AreMatching`.

## Matching at corresponding elements

Let `g ∈ G` and `x ∈ Dˣ` correspond, let `μ_g`, `ν_x` be associated right Haar measures on their
centralizers and let `σ_g`, `σ_x` be compatible quotient measures. The orders `ord(det ·)` and
`DivisionCutoff.ord F D` are invariant under conjugation, so on the conjugacy class of `g`
(respectively `x`) the cutoff is either the full coefficient or zero. By
`Corresponds.mem_coefficientWindow_iff` (module
`Langlands.JacquetLanglands.DivisionCoefficientMatchingParameters`), `g` lies in its window
exactly when `x` lies in its window.

*Outside the windows.* Both functions vanish on the whole conjugacy classes, so both orbital
integrals are zero.

*Inside the windows.* `generalLinearSupercuspidalCoefficientOrbital` (module
`Langlands.JacquetLanglands.GeneralLinearSupercuspidalCoefficientOrbitalProof`), applied to
`μ_Q`, `d` and the regular elliptic element `g`, gives a character value `θ` of `π` at `g⁻¹` and
a function `a` on `G ⧸ Z_G` with `a([t]) = f(t⁻¹ g t)` and `∫ a dμ_Q = d⁻¹ ℓ(v) θ`.
`Langlands.Representation.compactCentralCoefficientOrbital` (module
`Langlands.Representation.CompactCentralCoefficientOrbitalProof`), applied to `ν₁`, gives a
function `b` on `Dˣ ⧸ Z_D` with `c · b([t]) = f'(t⁻¹ x t)` and
`∫ b dν₁ = N⁻¹ k(w) tr τ(x⁻¹)`. Since `g⁻¹` and `x⁻¹` correspond (`Corresponds.inv`, module
`Langlands.JacquetLanglands.DivisionCoefficientMatchingParameters`), the character identity of the
pair (`IsJacquetLanglandsPair.character_eq`, module `Langlands.JacquetLanglands.Relation`)
together with `hasCharacterValue_trace` (module `Langlands.JacquetLanglands.LocalCharacter`)
gives `θ = (−1)^(n−1) tr τ(x⁻¹)`. With `ℓ(v) = k(w)` and `ν_Q = M ν₁`, the choice of `c` gives

`∫ a dμ_Q = ∫ c · b dν_Q`.

`exists_equal_mass_centralizerQuotients` (module
`Langlands.JacquetLanglands.DivisionCentralizerQuotientMass`) gives quotient measures on the
quotients of the two centralizers by their scalar subgroups, compatible with `μ_g` and `ν_x` and
the measures induced by the same `η`, with the same positive finite total mass `m`.
`integral_centerQuotient_eq_mass_mul_orbitalIntegral` (module
`Langlands.Analysis.Local.CentralQuotientOrbitalIntegral`) rewrites the two sides as
`m · O_g(f; σ_g)` and `m · O_x(f'; σ_x)`. Cancelling `m` gives the equality of the orbital
integrals.

## Source

The two coefficient formulas and the matching convention follow Deligne, Kazhdan and Vignéras,
*Représentations des algèbres centrales simples p-adiques* (1984), Introduction §g, printed
pp. 36–37 (formal degree and formula (a)), and §B.2.a, printed p. 83 (matching of functions on
`GL_n(F)` and `Dˣ`). The character identity with the sign `(−1)^(n−1)` is part of the local
Jacquet–Langlands relation `IsJacquetLanglandsPair`.

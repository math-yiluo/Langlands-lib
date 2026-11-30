# The uniform bound for elliptic Schwartz orbital integrals from local constancy and nearby finiteness

Lean module: `Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundReduction`, namespace
`Langlands.BaseChange`.

`EllipticSchwartzOrbitalUniformBoundReductionStatement.{u}` is the implication

`EllipticHeckeOrbitalLocalConstancyStatement.{u} → EllipticSchwartzOrbitalNearbyFinitenessStatement.{u} → EllipticSchwartzOrbitalUniformBoundStatement.{u}`

between the propositions of the modules of the same names in `Langlands.BaseChange`. The
theorem `ellipticSchwartzOrbitalUniformBoundReduction` proves it. The module proves none of the
three propositions outright.

All three propositions concern a nonarchimedean local field `F` of characteristic zero,
`0 < n`, `G = GL_n(F)` with center `Z`, a Haar measure `μ` on `G ⧸ Z` and a regular elliptic
`γ`. The orbital integral of `f` at `x` is the integral of `gZ ↦ f(g x g⁻¹)` against `μ`. The
first premise says that, for a compact open subgroup `K`, these integrals are constant on one
neighbourhood of `γ` for all compactly supported `K`-bi-invariant `f`. The second premise gives
an exponent `r` and, in every neighbourhood of `γ`, a point where the orbital integral of the
majorant `Φ = Ξ (1 + σ)^(-r)` is finite (`Ξ = minorSphericalWeight F n`, `σ = matrixHeight F n`).
The conclusion bounds the orbital integrals of `Φ` uniformly on a neighbourhood of `γ`.

## Mathematical origin

This is the argument in Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*,
Progr. Math. 101, Birkhäuser (1991), proof of Corollary 2, printed p. 106 (Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`, PDF page = printed
page + 11). There the majorant `φ = Ξ (1 + ‖ ‖)^{-N}` is fixed by a compact open subgroup, its
orbital integrals converge for almost all regular elements, and the germ expansion of
Proposition 1 carries the convergence to every point and makes it uniform near `γ`. At a
regular elliptic point the germ expansion has the single trivial term, which is the first premise.

The passage from compactly supported test functions to the majorant follows the proof of
Corollary 4.8.4 in A. J. Silberger, *Introduction to harmonic analysis on reductive p-adic
groups*, Princeton University Press (1979), printed p. 215 (Literature ID
`silberger-1979-harmonic-analysis`, PDF page = printed page + 6). For an elliptic Cartan subgroup
`Γ`, `γ₀ ∈ Γ'` and a Schwartz function `f` bi-invariant under an open compact subgroup `K₀`, the
proof fixes a neighbourhood `ω` of `γ₀` in `Γ'` on which `|D|` is constant and the orbital
integrals of `C_c(G/K₀)` are constant (Corollary 4.8.3). It truncates `f` to an increasing
exhausting sequence of open compact sets `Ω_i = Ω_i K₀`. The truncations have equal orbital
integrals at every point of `ω`. Since the limit exists almost everywhere on `ω`
(Corollary 4.7.3), it exists at every point of `ω` and equals the value at `γ₀`. The proof
below runs the same argument for the nonnegative majorant, with the truncations `σ ≤ R` and
monotone convergence.

## Auxiliary results

`F` is a field with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`, and
`k ∈ GL_n(F)` is integral when `entryNorm k ≤ 1` and `entryNorm k⁻¹ ≤ 1`.

- `matrixHeight_inv`: `σ(y⁻¹) = σ(y)`.
- `matrixHeight_mul_left_of_entryNorm_le_one`: `σ(k y) = σ(y)` for integral `k`. This follows
  from `matrixHeight_inv` and the right-hand version `matrixHeight_mul_of_entryNorm_le_one` of
  `Langlands.BaseChange.EllipticSchwartzOrbitalContinuityReduction`.
- `minorNorm_le_one_of_entryNorm_le_one`: a matrix with integral entries has integral minors, by
  `residueNormalizedAbsoluteValue_det_le_pow` of `Langlands.BaseChange.EllipticConjugationCompactness`.
- `abs_det_eq_one_of_entryNorm_le_one`: an integral `k` has `|det k| = 1`, since `|det k|` and
  `|det k⁻¹|` are at most `1` with product `1`.
- `minorSphericalWeight_mul_of_entryNorm_le_one`: `Ξ(k y) = Ξ(y) = Ξ(y k)` for integral `k`, by
  `minorNorm_mul_le` in both directions and `|det k| = 1`.
- `entries_le_exp_of_matrixHeight_le`: if `σ(y) ≤ R`, the entries of `y` and `y⁻¹` have absolute
  value at most `e^R`, because `max(entryNorm y, entryNorm y⁻¹) ≥ 1` (`one_le_max_entryNorm`).

## Proof of `ellipticSchwartzOrbitalUniformBoundReduction`

1. The second premise gives `r`. `exists_openSubgroup_entryNorm_le_one` and
   `LocalFieldTopology.generalLinear_compactOpen` give a compact open subgroup `K` of integral
   elements. The first premise, applied to `K`, gives an open `U ∋ γ`. Put
   `U' = U ∩ {regular elliptic}`, which is open by `isOpen_regularElliptic`. The second premise
   applied to `U'` gives `x₀ ∈ U'` with a finite orbital integral of `Φ`.
2. For `R ∈ ℕ` let `Φ_R = Φ` where `σ ≤ R` and `Φ_R = 0` elsewhere. By the auxiliary results
   `Φ_R` is bi-invariant under `K`, hence continuous (`Langlands.Plancherel.LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant`), and
   its support lies in the compact set of `isCompact_generalLinear_entry_le` for `e^R`.
3. For regular elliptic `x`, the function `gZ ↦ Φ_R(g x g⁻¹)` is continuous on `G ⧸ Z`. Its
   support lies in the image of the compact set given by `exists_isCompact_conj_entry_le` for
   `C = {x}`, so it is integrable (`Continuous.integrable_of_hasCompactSupport`). Here `G ⧸ Z`
   is Hausdorff because the center is closed.
4. For `x ∈ U'` the first premise, applied to the complex-valued `Φ_R`, equates the Bochner
   integrals at `x` and at `γ`. They are real (`integral_complex_ofReal`), and for these
   integrable nonnegative functions they equal the lower integrals
   (`ofReal_integral_eq_lintegral_ofReal`).
5. As `R` grows, `Φ_R` increases to `Φ`. Monotone convergence (`lintegral_iSup`) gives equality
   of the lower integrals of `Φ` at `x ∈ U'` and at `γ`.
6. The common value is finite, being the value at `x₀`. It is the bound `B` of the conclusion, on
   the neighbourhood `U'`.

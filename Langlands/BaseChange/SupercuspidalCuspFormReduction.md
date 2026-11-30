# Supercuspidal cusp-form pseudo-coefficients from the local elliptic orbital formula

Lean module: `Langlands.BaseChange.SupercuspidalCuspFormReduction`.

## The reduction

`SupercuspidalCuspFormReductionStatement.{u, uV}` is the implication

`SupercuspidalCoefficientEllipticOrbitalStatement.{u, u, uV} →
  EllipticCharacterNearOneStatement.{u, uV} → SupercuspidalCuspFormStatement.{u, uV}`,

and the theorem `supercuspidalCuspFormReduction` proves it. The three propositions are:

- `Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbitalStatement` (module of the same
  name): the twisted local elliptic orbital formula for cut-off supercuspidal coefficients
  (Henniart–Lemaire II.4.10). It is used here only with `E = F`, `σ = 1`, `l = 1` and the identity
  intertwiner. Then it says: for an irreducible supercuspidal `π` of `GL_n(F)`, `0 < n`, a vector
  `v`, a smooth linear form `ℓ`, the cut-off coefficient `φ(x) = b(x) ℓ(π(x⁻¹) v)` with `b` the
  indicator of `0 ≤ ord det x < n`, a regular elliptic `γ` and a value `Θ` of the character of `π`
  at `γ⁻¹`, the function `x ↦ b(x) ℓ(π(x⁻¹ γ x)⁻¹ v)` has compact support and
  `∫ b(x) ℓ(π(x⁻¹ γ x)⁻¹ v) dμ(x) = Θ · tr π(φ)`.
- `Langlands.JacquetLanglands.EllipticCharacterNearOneStatement`: the character of an irreducible
  essentially square-integrable representation is a nonzero constant on the regular elliptic
  elements near `1` (Henniart–Lemaire II.6.7).
- `Langlands.BaseChange.SupercuspidalCuspFormStatement`: the target, a test function with
  vanishing constant terms that is a pseudo-coefficient of `π`, kills the other irreducible
  admissible representations with the same central character, and has nonzero orbital integrals
  at the regular elliptic elements near `1`.

## Auxiliary results

- `irreducible_mirror`: over a field, the mirror (`Polynomial.mirror`) of an irreducible
  polynomial is irreducible. A factorization of the mirror mirrors back to one of the polynomial
  (`Polynomial.mirror_mirror`, `Polynomial.mirror_mul_of_domain`), and mirroring preserves the
  degree, hence the units.
- `isRegularElliptic_inv`: in characteristic zero the inverse of a regular elliptic element of
  `GL_n(F)` is regular elliptic. By `Matrix.charpoly_inv` and `Matrix.reverse_charpoly` the
  characteristic polynomial of `γ⁻¹` is a unit times the reverse of that of `γ`. That polynomial
  has nonzero constant term `±det γ`, so its reverse is its mirror, which is irreducible. In
  characteristic zero irreducible polynomials are separable (`Irreducible.separable`).
- `hasCharacterValue_of_twist`: if `χ` is a character with open kernel and `g ∈ ker χ`, a
  character value of the twist `χ ⊗ ρ` at `g` is a character value of `ρ` at `g`. On test
  functions supported in the kernel, multiplication by `χ` is the identity, and
  `Character.distribution_twist_weightedTest` gives `tr (χ ⊗ ρ)(f) = tr ρ(χ f)`.
- `exists_characterValue_inv_ne_zero`: given `EllipticCharacterNearOneStatement`, for an
  irreducible supercuspidal `π` of `GL_n(F)`, `0 < n`, there are `Θ ≠ 0` and a neighbourhood `U`
  of `1` such that every regular elliptic `γ ∈ U` has `ord det γ = 0` and the character of `π` has
  the value `Θ` at `γ⁻¹`. By `exists_isSquareIntegrable_realPowerTwist` some twist
  `Q = |det|^t ⊗ π` is irreducible and square-integrable, hence essentially square-integrable
  (`IsSquareIntegrable.isEssentiallySquareIntegrable`), and the near-one statement gives `c ≠ 0`
  and `U₀`. Take `U = {γ | γ⁻¹ ∈ U₀, ord det γ = 0}`. For regular elliptic `γ ∈ U`, `γ⁻¹` is
  regular elliptic and in `U₀`, so `Q` has the value `c` at `γ⁻¹`. Since `|det γ⁻¹| = 1`,
  `hasCharacterValue_of_twist` transfers this value to `π`.

## Proof of the reduction

Fix `F`, `n`, an irreducible supercuspidal `π` with central character `χ`, and a Haar measure
`μ`.

*Rank zero.* `exists_supercuspidalCuspForm_of_rank_le_one`
(`Langlands.BaseChange.SupercuspidalCuspFormSmallRank`) gives all four conclusions.

*Positive rank.* The test function is the one of
`SupercuspidalCutoff.exists_cuspForm_pseudoCoefficient`, rebuilt so that its formula stays
available. Choose `s ≠ 0`, a smooth `ℓ₀` with `ℓ₀(s) ≠ 0`
(`CompactCoefficientSemisimplicity.exists_smooth_dual_separating`), the smooth form
`ℓ = SupercuspidalCutoff.formDual π ℓ₀ χ μ hn hsc hℓ₀ s`, the cut-off coefficient
`φ = SupercuspidalCutoff.cutoff π ℓ hn hsc hℓ s`, so `φ(x) = b(x) ℓ(π(x⁻¹) s)`, and the scalar
`c(s)` with `tr π(φ) = c(s)` (`exists_integratedAction_cutoff_self`,
`distribution_cutoff_self`). Here `c(s) ≠ 0` by `integral_cutoff_formDual_ne_zero`. Put
`f = c(s)⁻¹ φ`.

- *Constant terms.* `hasVanishingConstantTerms_cutoff`, scaled by `c(s)⁻¹`.
- *Traces.* `tr π(f) = c(s)⁻¹ c(s) = 1`, and `tr π'(f) = 0` for every irreducible admissible
  `π' ≇ π` with central character `χ` by `distribution_cutoff_eq_zero`. Together with the
  central character of `π` this gives `IsPseudoCoefficient μ χ π hπ f`; the tempered hypothesis
  there is not used.
- *Orbital integrals.* Take `Θ ≠ 0` and `U` from `exists_characterValue_inv_ne_zero`. Let
  `γ ∈ U` be regular elliptic and let `μγ`, `νγ` be a right Haar measure on the centralizer and a
  compatible quotient measure. Apply `SupercuspidalCoefficientEllipticOrbitalStatement` with
  `E = F`, `σ = 1` (`isCyclicAlgebra_one`), `l = 1`, `A` the identity intertwiner, `v = s`, the
  smooth form `ℓ`, the function `φ`, and `δ = γ`. Then `γ` is associated with itself
  (`IsNormAssociated`, with conjugating element `1`), and the identity-twisted character value is
  the ordinary one (`hasTwistedCharacterValue_one_iff`, `twistedDistribution_one`). The statement
  gives compact support of `k(x) = b(x) ℓ(π(x⁻¹ γ x)⁻¹ s)` and `∫ k dμ = Θ · c(s)`. Since
  `ord det(x⁻¹ γ x) = ord det γ = 0`, the point `x⁻¹ γ x` lies in the window and
  `b(x) f(x⁻¹ γ x) = c(s)⁻¹ k(x)`. So `x ↦ b(x) f(x⁻¹ γ x)` has compact support and integral
  `Θ`. The determinant-window comparison `determinantWindowOrbitalIntegral`
  (`Langlands.BaseChange.DeterminantWindowOrbitalIntegral`) identifies this integral with
  `μγ.real {h | 0 ≤ ord det h < n} • orbitalIntegral γ νγ f`. As `Θ ≠ 0`, the orbital integral is
  nonzero.

## Sources

The route is that of Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n`
en caractéristique non nulle*, Mémoires de la Société Mathématique de France, nouvelle série,
no. 124 (2011), II.6.7, printed p. 123 (PDF p. 131): the local simple trace formula identifies the
elliptic orbital integrals of the pseudo-coefficient with the character, and the character is a
nonzero constant near `1`. There the local field has positive characteristic (§II.6.1); the
argument itself does not use this, and the two inputs are the characteristic-zero propositions
named above. This module proves only the implication.

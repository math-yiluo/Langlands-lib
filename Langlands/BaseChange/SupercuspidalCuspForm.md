# Supercuspidal cusp-form pseudo-coefficients

The theorem `Langlands.BaseChange.supercuspidalCuspForm` proves
`SupercuspidalCuspFormStatement.{u, uV}` for all ranks over a characteristic-zero
nonarchimedean local field. It supplies `supercuspidalCuspFormReduction` with
`supercuspidalCoefficientEllipticOrbital` and the character result
`ellipticCharacterNearOneFromTransfer squareIntegrableTransferExistence`. The transfer is
instantiated at universe `0` for the carrier of the division-algebra representation. The
field universe `u` and the split representation universe `uV` remain arbitrary.

## Rank zero

The reduction uses `exists_supercuspidalCuspForm_of_rank_le_one`. The group `GL₀(F)` is a
singleton, and irreducibility forces the representation to be one-dimensional. The
normalized compact open subgroup indicator has integrated action equal to the identity
and hence trace one. There are no proper block parabolics, and irreducible representations
of the same central character are equivalent. The orbital quotient is a singleton with
positive mass for any compatible quotient measure. The orbital integral on the indicator's
support is that mass times the reciprocal of the subgroup's Haar measure.

## Positive rank

The reduction uses `SupercuspidalCutoff` to construct a coefficient
`φ(x) = b(x) ℓ(π(x⁻¹)s)` for a vector `s` and a smooth linear form `ℓ`. Here `b` is the
indicator of the determinant window `0 ≤ ord det x < n`. The cutoff theorem
`hasVanishingConstantTerms_cutoff` gives vanishing constant terms. The trace on `π` is a
nonzero scalar `c` by `distribution_cutoff_self` and `integral_cutoff_formDual_ne_zero`.
The theorem `distribution_cutoff_eq_zero` gives trace zero on each inequivalent
irreducible admissible representation with the given central character. These facts give
both trace clauses and the constant-term clause for `f = c⁻¹ φ`.

The character result uses square-integrable transfer to the units of the central division
algebra of Brauer invariant `1/n`. The finite-dimensional smooth representation on the
division side acts trivially near the identity. Matching regular elliptic elements gives
the signed dimension as a common nonzero character value `Θ` on the split side near the
identity. The reduction uses a square-integrable determinant-power twist of `π` and
restricts to determinant valuation zero, where the twisted and original character values
agree. It also pulls the character neighborhood back by inversion. Regular ellipticity is
preserved by inversion, so the resulting neighborhood gives the value `Θ` at `γ⁻¹`.

The degree-one specialization of the elliptic orbital formula then gives
`∫ b(x) ℓ(π((x⁻¹ γ x)⁻¹)s) dμ(x) = Θ c` with compact support of the integrand.
Conjugation preserves the determinant valuation, so `b(x⁻¹ γ x) = 1` there and
`∫ b(x) f(x⁻¹ γ x) dμ(x) = Θ`. For each right Haar measure on the centralizer and each
compatible quotient measure, `determinantWindowOrbitalIntegral` identifies this last
integral with the mass of the determinant window in the centralizer times the ordinary
orbital integral. Since `Θ ≠ 0`, the orbital integral is nonzero for every such choice.

## Sources

The construction composes the local elliptic orbital formula and the character argument near
the identity used by Henniart–Lemaire, *Changement de base et induction automorphe pour
GLₙ en caractéristique non nulle*, Mémoires de la Société Mathématique de France,
nouvelle série, no. 124 (2011), §II.4.10, Lemma 2, printed pp. 93–94, and §II.6.7,
printed p. 123. The characteristic-zero transfer is the direction from the split group
to the division algebra in Deligne–Kazhdan–Vignéras, *Représentations des algèbres
centrales simples p-adiques* (1984), principal theorem, printed p. 34.

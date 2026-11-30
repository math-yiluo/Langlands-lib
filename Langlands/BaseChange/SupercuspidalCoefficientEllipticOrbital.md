# Twisted elliptic orbital integrals of windowed supercuspidal coefficients

The module `Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbital` proves the theorem
`Langlands.BaseChange.supercuspidalCoefficientEllipticOrbital`, whose type is
`SupercuspidalCoefficientEllipticOrbitalStatement.{u, v, uW}` (module
`Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbitalStatement`), with its three universe
parameters free. In words: for a nonarchimedean local field `F` of characteristic zero, a
field `E` that is a cyclic `F`-algebra of degree `l` with generator `σ`, an irreducible
supercuspidal
representation `τ` of `GL_n(E)` (`0 < n`) with a σ-intertwiner `A`, a Haar measure `μ`, `v ∈ W`,
a smooth linear form `ℓ`, the cut-off coefficient `φ(x) = b(x) ℓ(τ(x)⁻¹ v)` with
`b = determinantWindow F (n * l)`, an element `δ` associated with a regular elliptic `γ` and a
value `Θ` at `δ⁻¹` of the distribution `f ↦ tr(τ(f) ∘ A⁻¹)`, the function
`x ↦ b(x) ℓ(τ(x⁻¹ δ x^σ)⁻¹ v)` has compact support and its `μ`-integral is
`Θ · tr(τ(φ) ∘ A)`.

## Notation

Write `x^σ = entrywiseAut σ n x`, `c(z) = ℓ(τ(z)⁻¹ v)` and

`I(g, x) = b(x) c(x⁻¹ g⁻¹ x^σ)`   for `g, x ∈ GL_n(E)`.

The integrand of the statement is `I(δ⁻¹, ·)`. The function `I` is locally constant on
`GL_n(E) × GL_n(E)`, by `isLocallyConstant_determinantWindow` (module
`Langlands.BaseChange.DeterminantWindow`), local constancy of the orbit map of `v`
(`Hecke.orbitMap_locallyConstant`, module `Langlands.Representation.Hecke.ActionIntegrand`) and
continuity of `x ↦ x^σ` (`continuous_entrywiseAut`, module
`Langlands.BaseChange.CyclicAlgebraTopology`).

## Uniform support

The σ-elliptic set is open (`isOpen_setOf_isSigmaElliptic`, module
`Langlands.BaseChange.EllipticLocusClopen`) and the norm determinant order `determinantNormOrder`
is locally constant (`isLocallyConstant_determinantNormOrder`, module
`Langlands.BaseChange.DeterminantWindowOrbit`), so `exists_isCompact_isClopen_subset` (module
`Langlands.JacquetLanglands.LocalCharacter`) gives a compact open neighbourhood `Y` of `δ`
consisting of σ-elliptic elements of the same norm determinant order as `δ`.

For `y ∈ Y` and `x ∈ GL_n(E)` put `z = x⁻¹ y x^σ`. By `determinantNormOrder_mul`,
`determinantNormOrder_inv` and `determinantNormOrder_twistedConj` (module
`Langlands.BaseChange.DeterminantWindowOrbit`), `δ⁻¹ z` has norm determinant order `0`.
`supercuspidalWindowCoefficientCuspForm` (module
`Langlands.BaseChange.SupercuspidalWindowCoefficientCuspForm`), applied with the window of length
`1`, the constant function `1` and the vector `τ(δ⁻¹) v`, gives a Schwartz–Bruhat function `φ₀`
with `φ₀(δ⁻¹ z) = c(z)` for all such `z`. Hence `c(z) ≠ 0` forces `z` into the compact set
`C = δ · support φ₀`.

`exists_compact_windowed_twistedConjugators` (module
`Langlands.BaseChange.EllipticWindowCompactness`), applied to `Y` and `C`, gives a compact
`K ⊆ GL_n(E)` containing every `x` with `I(g, x) ≠ 0` for some `g` with `g⁻¹ ∈ Y`. Taking
`g = δ⁻¹` proves the first conclusion: `I(δ⁻¹, ·)` has compact support.

## Smearing

Since `I` is locally constant and `K` is compact, there is a neighbourhood of `δ⁻¹` on which
`I(g, x) = I(δ⁻¹, x)` for all `x ∈ K`; for `x ∉ K` both sides vanish when `g⁻¹ ∈ Y`. So
`I(g, ·) = I(δ⁻¹, ·)` for all `g` near `δ⁻¹`. The hypothesis `HasTwistedCharacterValue`, for
the measure `μ`, gives an open neighbourhood `U` of `δ⁻¹` with
`tr(τ(f) ∘ A⁻¹) = Θ ∫ f dμ` for every Schwartz–Bruhat `f` supported in `U`. Let `f` be the
characteristic function (`Hecke.TestFunction.characteristic`, module
`Langlands.Representation.Hecke.TestFunction`) of a compact open neighbourhood `Ω` of `δ⁻¹`
contained in `U` and in the region where `g⁻¹ ∈ Y` and `I(g, ·) = I(δ⁻¹, ·)`. Its integral
`μ(Ω)` is positive and finite.

The kernel `(g, x) ↦ f(g) I(g, x)` is continuous with support in `support f × K`, so Fubini
(`MeasureTheory.integral_integral_swap_of_hasCompactSupport`, Mathlib) gives

`μ(Ω) ∫ I(δ⁻¹, x) dμ(x) = ∫∫ f(g) I(g, x) dμ(g) dμ(x)`.

Since `c(x⁻¹ g⁻¹ x^σ) = ℓ(τ(x^σ)⁻¹ τ(g) τ(x) v)`, the inner integral is
`b(x) ℓ(τ(x^σ)⁻¹ T τ(x) v)` with `T = τ(f)`, by `Hecke.integratedAction_dual` (module
`Langlands.Representation.Hecke.IntegratedAction`).

## Evaluating the average

The private lemma `windowed_average_integratedAction` computes, for every Schwartz–Bruhat `f`
and `T = τ(f)`,

`∫ b(x) ℓ(τ(x^σ)⁻¹ T τ(x) v) dμ(x) = tr(τ(φ) ∘ A) · tr(τ(f) ∘ A⁻¹)`.

Its proof:

- `T` has finite rank by admissibility (`Character.finiteRankIntegratedAction`, module
  `Langlands.Representation.Character.Basic`). In a basis `e_i` of its image write
  `T q = Σ_i L_i(q) e_i` and put `w_i = A⁻¹ e_i`.
- The private lemma `sigmaIntertwiner_apply_rep` restates `A τ(x) = τ(x^σ) A`, so
  `τ(x^σ)⁻¹ e_i = A τ(x)⁻¹ w_i` and the integrand is
  `Σ_i b(x) (ℓ ∘ A)(τ(x)⁻¹ w_i) L_i(τ(x) v)`.
- The form `ℓ ∘ A` is smooth (private lemma `smoothDual_comp_sigmaIntertwiner`: it is fixed by
  the preimage under `x ↦ x^σ` of an open subgroup fixing `ℓ`). By
  `supercuspidalWindowCoefficientCuspForm`, `x ↦ b(x) (ℓ ∘ A)(τ(x)⁻¹ w_i)` is a Schwartz–Bruhat
  function `f_i`. By `Hecke.integratedAction_dual` and `supercuspidalWindowSchurOrthogonality`
  (module `Langlands.BaseChange.SupercuspidalWindowSchurOrthogonality`), which gives `d ≠ 0`
  with `τ(f_i) u = d ℓ(A u) w_i`, the `i`-th term integrates to `d ℓ(A v) L_i(w_i)`.
- `FiniteRankEnd.trace_eq_of_factorization` (module `Langlands.LinearAlgebra.FiniteRankTrace`),
  applied to the factorization of `T ∘ A⁻¹` through the image of `T`, gives
  `Σ_i L_i(w_i) = tr(τ(f) ∘ A⁻¹)`.
- The same Schur identity for `φ`, with `τ(φ) u = d ℓ(u) v`, and the rank-one trace identity
  `twistedDistribution_eq_of_integratedAction` (module
  `Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingReduction`) give
  `tr(τ(φ) ∘ A) = d ℓ(A v)`.

Here the window has length `n · [E : F]`, which is `n l` by `IsCyclicAlgebra`.

## Conclusion

For the characteristic function `f` of `Ω`, the character value gives
`tr(τ(f) ∘ A⁻¹) = Θ μ(Ω)`. Hence

`μ(Ω) ∫ I(δ⁻¹, x) dμ(x) = tr(τ(φ) ∘ A) · Θ μ(Ω)`,

and cancelling `μ(Ω) ≠ 0` gives the second conclusion.

## Sources and provenance

The statement is formulated for this Library; see the Markdown of
`SupercuspidalCoefficientEllipticOrbitalStatement`. Its untwisted case is an instance of the
relation between elliptic orbital integrals and characters of contragredient representations
in Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique
non nulle*, Mém. SMF 124 (2011), II.4.10, Lemme 2 and Remarques (2)–(3), printed pp. 93–94. The
twisted characters `tr(Π(φ) ∘ A)` are those of II.2.7, printed pp. 66–67, and II.2.9,
Remarque (5), printed p. 70, describes the intertwiner of the contragredient, which explains
why the value at `δ⁻¹` of the twisted character of `A⁻¹` appears. The σ-conjugacy, the norm,
the association and elliptic elements follow I.2.2–I.2.3, printed pp. 11–13. Source ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.

The proof above is the route sketched in the Markdown of the statement: compact support,
smearing over a neighbourhood of `δ⁻¹`, Schur orthogonality for the window cut-off and the
character value. Schur orthogonality (D. Renard, *Représentations des groupes réductifs
p-adiques*, 2026 version, IV.3.3, Lemme (i) and Remarque, printed pp. 101–102) and compact
support of supercuspidal coefficients modulo the centre (Renard 2026, VI.2.1, Théorème, printed
pp. 137–138) enter only through `supercuspidalWindowSchurOrthogonality` and
`supercuspidalWindowCoefficientCuspForm`. Source ID
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

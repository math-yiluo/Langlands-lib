# Elliptic matching of cut-off supercuspidal coefficients

The module `Langlands.BaseChange.SupercuspidalCoefficientEllipticMatching` proves the theorem
`Langlands.BaseChange.supercuspidalCoefficientEllipticMatching`, whose type is
`SupercuspidalCoefficientEllipticMatchingStatement.{u, v, uV, uW}` (module
`Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingStatement`) with its four universe
parameters free.

## Statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero, `E : Type v` a field
that is a cyclic `F`-algebra of degree `l` with generator `σ` (`IsCyclicAlgebra σ l`) and with
its module topology, and `0 < n`. Let `τ` be an irreducible supercuspidal representation of
`GL_n(E)` on `W : Type uW` with a σ-intertwiner `A` (`A τ(g) = τ(g^σ) A`), `π` an irreducible
supercuspidal representation of `GL_n(F)` on `V : Type uV`, and `c ≠ 0` a complex number.
Assume that for every `δ ∈ GL_n(E)` associated with a regular elliptic `γ ∈ GL_n(F)`
(`IsNormAssociated σ l δ γ`, `IsRegularElliptic γ`) there is `a` such that the character of `π`
has the value `a` at `γ⁻¹` and the distribution `φ ↦ tr(τ(φ) ∘ A⁻¹)` has the value `c a` at
`δ⁻¹`. Then for all Haar measures `μF` on `GL_n(F)` and `μE` on `GL_n(E)` there are
Schwartz–Bruhat functions `φ` on `GL_n(E)` and `f` on `GL_n(F)` such that

1. `φ` and `f` have vanishing constant terms (`HasVanishingConstantTerms`);
2. `f(γ) = 0` for every regular elliptic `γ` that is not a norm;
3. `φ` and `f` concord at every associated pair `(δ, γ)` with `γ` regular elliptic
   (`ConcordAt σ l μF μE φ f δ γ`);
4. `tr(τ(φ) ∘ A) ≠ 0` (`twistedDistribution μE τ hτ.1 A.toLinearMap φ ≠ 0`).

The statement module's Markdown gives the notation and the reasons for the form of the
hypothesis.

## Proof

The proof is one application of

`supercuspidalCoefficientEllipticMatchingReduction :
SupercuspidalCoefficientEllipticMatchingReductionStatement.{u, v, uV, uW}`

(module `Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingReduction`), an
implication with six premises: three statements about cut-off coefficients, each at the
universes `{u, v, uW}` (the extension `E : Type v` over `F : Type u`, representation spaces in
`Type uW`) and at `{u, u, uV}` (the field `F` over itself, with `σ = 1` and `l = 1`,
representation spaces in `Type uV`). The six premises are supplied by three theorems, each
proved with free universe parameters and instantiated twice. Write
`b_m = determinantWindow F m` for the indicator of `0 ≤ ord_F N_{E/F}(det x) < m` on `GL_n(E)`
(module `Langlands.BaseChange.DeterminantWindow`).

- `supercuspidalWindowCoefficientCuspForm : SupercuspidalWindowCoefficientCuspFormStatement`
  (module `Langlands.BaseChange.SupercuspidalWindowCoefficientCuspForm`). For a supercuspidal
  `τ`, a smooth linear form `ℓ`, a vector `w`, a window length `m` and a locally constant `ψ`
  on `E^×`, the function `x ↦ b_m(x) ψ(det x) ℓ(τ(x)⁻¹ w)` is Schwartz–Bruhat and has
  vanishing constant terms.
- `supercuspidalWindowSchurOrthogonality : SupercuspidalWindowSchurOrthogonalityStatement`
  (module `Langlands.BaseChange.SupercuspidalWindowSchurOrthogonality`). For the window of
  length `n [E : F]`, an irreducible supercuspidal `τ` and a Haar measure there is `d ≠ 0` such
  that every cut-off coefficient `φ = b_{n [E : F]} · ℓ(τ(·)⁻¹ w)` acts by the rank-one
  operator `τ(φ) x = d ℓ(x) w`.
- `supercuspidalCoefficientEllipticOrbital : SupercuspidalCoefficientEllipticOrbitalStatement`
  (module `Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbital`). For `δ` associated
  with a regular elliptic `γ` and a value `Θ` at `δ⁻¹` of the distribution
  `f ↦ tr(τ(f) ∘ A⁻¹)`, the function `x ↦ b_{nl}(x) ℓ(τ(x⁻¹ δ x^σ)⁻¹ v)` has compact support
  and its integral is `Θ · tr(τ(φ) ∘ A)` for the cut-off coefficient `φ` of `(ℓ, v)`.

The exact propositions are in the three statement modules
`SupercuspidalWindowCoefficientCuspFormStatement`,
`SupercuspidalWindowSchurOrthogonalityStatement` and
`SupercuspidalCoefficientEllipticOrbitalStatement` of `Langlands.BaseChange`.

From these the reduction constructs the two functions as follows (its paired Markdown gives the
computation). It chooses a smooth form `λ` and `u₀` with `λ(u₀) ≠ 0` for `τ`, and `λ'`, `w`
with `λ'(w) ≠ 0` for `π`, and puts `v = A⁻¹ u₀`. Then

- `φ = b_{nl} · λ(τ(·)⁻¹ v)` on `GL_n(E)`, a cusp form by the first theorem, with
  `T_E = tr(τ(φ) ∘ A) = d_E λ(u₀) ≠ 0` by the second;
- `f = b_{nl} · ψ(det) · λ'(π(·)⁻¹ w)` on `GL_n(F)`, where `ψ = κ · 1_H`, `H = N_{E/F}(E^×)` is
  the open subgroup of norms in `F^×` and `κ = c T_E / T_F` with
  `T_F = tr π(b_n · λ'(π(·)⁻¹ w)) = d_F λ'(w) ≠ 0`. It is a cusp form by the first theorem
  for `F` over itself. A regular elliptic `γ` that is not a norm has `det γ ∉ H`
  (`ellipticNormCriterion`, module `Langlands.BaseChange.EllipticNormCriterion`), so
  `f(γ) = 0`.

For an associated pair `(δ, γ)`, the third theorem evaluates the integrals of the windowed
conjugates of the two coefficients over the whole groups as `c a T_E` and `a T_F`. The Weil
integration formula for the compatible quotient measures turns these into
`C_δ Λ_σ(φ, δ) = b_{nl}(δ) c a T_E` and `C_γ Λ(f, γ) = b_{nl}(γ) κ a T_F`, where `C_δ` and
`C_γ` are the masses of the windows `b_{nl}` and `b_n` in the σ-centralizer of `δ` and in the
centralizer of `γ`. These masses are equal for associated measures, and nonzero, and
`b_{nl}(δ) = b_{nl}(γ)` because `N_{E/F}(det δ) = det γ`. Hence
`Λ_σ(φ, δ) = Λ(f, γ)`, which is concordance.

## Relation to the sketch in the statement module

The Markdown of the statement module sketches the argument with windows normalized by a Haar
measure of `F^×` and with the formal degrees. The proof here follows the same five steps with
one change of bookkeeping: the windows are plain indicators, the constant is
`κ = c T_E / T_F` in terms of the two nonzero traces, and the volumes of the centralizers
modulo `F^×` are replaced by the window masses `C_δ = C_γ`, which cancel.

## Sources

- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011). I.2.5, printed pp. 17–18: associated
  measures and concordance of functions, the notions in the conclusion. II.4.10, Lemme 2 and
  Remarques (2)–(3), printed pp. 93–94: the simple local trace formula for elliptic functions on
  `GL_n(F)`, where elliptic orbital integrals are paired with the characters of the
  contragredients. II.6.3–II.6.4, printed pp. 119–121: the use of matrix coefficients of
  cuspidal representations as test functions at an auxiliary place. II.2.7–II.2.9, printed
  pp. 66–70: twisted characters and σ-lifts. The theorem is the Library's formulation of the
  elliptic part of that matching; the book does not state it in this form.
- J. Arthur, L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula* (1989), Chapter 1, Lemma 1.4, printed pp. 8–9: a regular elliptic element is a norm
  if and only if its determinant is a norm (in the Library, `ellipticNormCriterion`).
- D. Renard, *Représentations des groupes réductifs p-adiques* (version of 2026). VI.2.1,
  printed pp. 137–138: supercuspidal representations are those whose matrix coefficients are
  compactly supported modulo the centre. IV.3.3, Lemma and Remark, printed pp. 101–102: Schur
  orthogonality and the formal degree modulo the centre. These are the literature forms of the
  compact support and of the rank-one formula used through the first two theorems; the paired
  Markdown of their modules says how the Lean proofs obtain them.

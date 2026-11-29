# A nonzero twisted trace forces nonzero σ-orbital integrals on an open set

The module `Langlands.BaseChange.TwistedTraceOrbitalNonvanishingStatement` defines the
proposition `TwistedTraceOrbitalNonvanishingStatement.{u, v, uW}`. The file states the
proposition and does not prove it. The module
`Langlands.BaseChange.TwistedTraceOrbitalNonvanishingReduction` proves that it follows from
`TwistedCharacterLocalIntegrabilityStatement` at the same universe parameters.

## Notation

- `F : Type u` is a nonarchimedean local field of characteristic zero (`IsNonarchimedeanLocalField`,
  `CharZero`).
- `E : Type v` is a commutative `F`-algebra with its module topology over `F`, and `σ : E ≃ₐ[F] E`
  makes `E` a cyclic algebra of order `l` (`IsCyclicAlgebra σ l`: `E` is a finite reduced
  `F`-algebra of dimension `l`, `σ` has order `l`, and the elements fixed by `σ` are those of `F`).
  This covers a cyclic field extension `E/F` of degree `l` and the split algebra `F^l` with `σ` the
  cyclic shift, and also `F_v ⊗_F E` at a place `v` of a number field `F` for a cyclic extension
  `E/F`.
- `GL_n(E)` (`GeneralLinear n E`) carries the topology induced from `E` and its Borel σ-algebra;
  with these it is Hausdorff, locally compact and totally disconnected
  (`generalLinear_t2Space_of_finite`, `generalLinear_locallyCompactSpace_of_finite`,
  `generalLinear_totallyDisconnectedSpace_of_finite`).
- `x^σ` is the entrywise action `entrywiseAut σ n` of `σ` on `GL_n(E)`.
- `δ ∈ GL_n(E)` is σ-regular (`IsSigmaRegular σ l δ`) when it is associated with a regular
  semisimple element of `GL_n(F)`: its norm `δ δ^σ ⋯ δ^{σ^{l-1}}` is conjugate in `GL_n(E)` to the
  image of a regular semisimple `γ ∈ GL_n(F)` (Henniart–Lemaire I.1.2 for associated elements; the
  σ-regular set is written `G(E)_{σ-r}` there).
- `G^σ_δ(F) = {x ∈ GL_n(E) | x⁻¹ δ x^σ = δ}` is the σ-centralizer `sigmaCentralizer σ n δ`
  (Henniart–Lemaire I.2.2, printed p. 11).
- For a measure `νδ` on the coset space `G^σ_δ(F) \ GL_n(E)`, the σ-orbital integral
  `sigmaOrbitalIntegral σ n δ νδ φ` is `∫ φ(x⁻¹ δ x^σ) dνδ(x)`, the integral of the function that
  `φ(x⁻¹ δ x^σ)` induces on the coset space (Henniart–Lemaire I.2.4, printed pp. 15–16, where it is
  written `Λ^{G(E)}_σ(φ, δ)`). It is Mathlib's Bochner integral, which is `0` when the integrand is
  not integrable.
- `IsCompatible (sigmaCentralizer σ n δ) μ μδ νδ` says that `νδ` is the quotient of `μ` by `μδ`:
  `νδ` is nonzero, regular and right invariant, and the Weil integration formula
  `∫_{GL_n(E)} f dμ = ∫_{G^σ_δ(F) \ GL_n(E)} ∫_{G^σ_δ(F)} f(h x) dμδ(h) dνδ(x)` holds for compactly
  supported continuous `f` (module `Langlands.Analysis.Local.QuotientMeasure`).
- `τ` is a representation of `GL_n(E)` on a complex vector space `W : Type uW`, admissible
  (`IsAdmissible τ`) and irreducible (`τ.IsIrreducible`). A `SigmaIntertwiner σ n τ` is an
  isomorphism `A` of `τ` onto `τ^σ : g ↦ τ(g^σ)`, that is, a linear automorphism of `W` with
  `A ∘ τ(g) = τ(g^σ) ∘ A` (Henniart–Lemaire II.1.3 and II.2.7).
- For a Haar measure `μ` on `GL_n(E)` and a Schwartz–Bruhat function `φ` (locally constant, compactly
  supported), `twistedDistribution μ τ hτ A φ` is the twisted trace `tr(τ(φ) ∘ A)`, where
  `τ(φ) = ∫ φ(g) τ(g) dμ(g)` has finite rank by admissibility.

## Statement

`TwistedTraceOrbitalNonvanishingStatement.{u, v, uW}` says: for every `F`, `E`, `σ`, `l`, `n` as
above, every irreducible admissible `τ` of `GL_n(E)` on a space in `Type uW`, every `A`, every Haar
measure `μ` on `GL_n(E)` and every Schwartz–Bruhat `φ` with

`tr(τ(φ) ∘ A) ≠ 0`,

there is a nonempty open set `U ⊆ GL_n(E)` such that every `δ ∈ U` is σ-regular and, for every
measure `μδ` on `G^σ_δ(F)` that is a Haar measure and is right invariant, and every measure `νδ` on
`G^σ_δ(F) \ GL_n(E)` compatible with `μ` and `μδ`,

`∫ φ(x⁻¹ δ x^σ) dνδ(x) ≠ 0`.

The points of `U` need not be σ-elliptic, and `φ` need not be supported in the σ-regular set.
Different compatible choices of `μδ` and `νδ` change the σ-orbital integral by a positive factor,
so its nonvanishing does not depend on them; the statement quantifies over all of them so that it
can be applied with any choice. The class of measures `μδ` is that of the Library theorem
`integral_eq_zero_of_sigmaOrbitalIntegral_eq_zero` (module
`Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction`). At every σ-regular `δ` such
measures `μδ` and `νδ` exist: the Library theorem `regularOrbitalProfileExistence` (module
`Langlands.BaseChange.RegularOrbitalProfileExistence`) supplies, for every Haar measure `μ`, a
family `RegularOrbitalMeasures` of them over the σ-regular set.

## Provenance

This is derived content, formulated for this Library: it isolates a step of two globalization
arguments.

- Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
  non nulle*, Mém. SMF 124 (2011), II.6.16, printed p. 131 (PDF p. 139). At the place `v₀`, `φ_{v₀}`
  is a pseudo-coefficient of a σ-discrete series `Π₀`, and "il existe un élément
  `δ₀ ∈ G(F_{v₀})_{σ-e}` tel que `Λ^{G(E_{v₀})}_σ(φ, δ_{v₀}) ≠ 0`". Then a global `δ ∈ G(E)` is chosen
  "suffisamment proche de `δ_{v₀}` et `δ_{v₁}`, tel que `Λ^{G(E_{v_i})}_σ(φ_{v_i}, δ_{v_i}) ≠ 0`": the
  local σ-orbital integrals are nonzero on a neighbourhood of `δ_{v₀}`, which is why the statement
  asks for an open set and not for one point. On printed p. 132 (PDF p. 140) the same relation
  between a nonzero twisted trace and σ-orbital integrals, through the twisted Weyl integration
  formula (II.2.10, formula (1)), shows that `Π'_{v₀}` is σ-elliptic.
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120 (1989), Chapter 1. In the proof of Proposition 2.7, printed
  pp. 16–17 (PDF pp. 30–31), a global `δ*` approximating `δ` at `v₀` is used, and "the twisted
  orbital integral is smooth on the σ-regular set. Since `δ*_{v₀}` can be made close to `δ`, this
  proves the proposition". In §6.3 ("Discrete case", printed pp. 54–57), in the proof of
  Theorem 6.2 (b), printed p. 56 (PDF p. 70), the
  σ-elliptic twisted orbital integrals of a twisted pseudo-coefficient `φ_{v₀}` "are not identically
  0", and a cusp form is produced from them by the simple twisted trace formula (Lemma 2.5, printed
  pp. 13–15).

In these sources the existence of the point `δ₀` comes from the twisted Weyl integration formula
and the local integrability of twisted characters (Clozel 1987, Theorem 1; Arthur–Clozel,
Chapter 1, Proposition 2.2, printed pp. 11–12), and the open neighbourhood from the local
constancy of σ-orbital integrals on the σ-regular set. Differences from the sources: `φ` is any
Schwartz–Bruhat function with nonzero twisted trace rather than a pseudo-coefficient; `τ` is any
irreducible admissible representation with an isomorphism onto `τ^σ`; and the points of `U` are
σ-regular, not necessarily σ-elliptic. The setting is that of the Library's
`TwistedCharacterLocalIntegrabilityStatement` (characteristic zero, cyclic algebras).

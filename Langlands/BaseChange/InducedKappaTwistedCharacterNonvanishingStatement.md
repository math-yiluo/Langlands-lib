# Nonvanishing of induced `κ`-twisted characters on the regular set

`Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingStatement`
states that the `κ`-twisted distribution of a normalized parabolic induction
of irreducible `κ`-stable representations, for the induced operator, does not
vanish on the test functions supported in the regular semisimple set.

## The statement

Let `F` be a nonarchimedean local field of characteristic zero, `κ` a
continuous character `Fˣ →* Circle`, `B = (n₁, …, n_r)` a block shape of
`n > 0`, `π_a` irreducible admissible representations of `GL_{n_a}(F)` and
`A_a` operators with `IsKappaIntertwiner κ (π a) (A a)` (`A_a ≠ 0` and
`π_a(g) A_a = κ(det g) A_a π_a(g)`). Let `π = i(π₁, …, π_r)` be the normalized
induction from the standard upper parabolic subgroup of type `B`
(`LocalFieldData.normalizedProductInduced`) and `A` the induced operator
`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` (`inducedKappaIntertwiner`). Then
for every Haar measure `μG` on `GL_n(F)` (Borel σ-algebra) there is a
Schwartz–Bruhat function `φ` with `IsRegularSupported φ` and

```text
twistedDistribution μG π hπ A φ = tr(π(φ) ∘ A) ≠ 0.
```

The induced representation `π` need not be irreducible. For `r = 1` the
statement says that the twisted character of an irreducible `κ`-stable
representation does not vanish identically on the regular set.

## Use and sources

Henniart–Lemaire (2010), 4.10 (printed p. 77), apply their global comparison
to a component whose `κ`-lift has a twisted character that does not vanish
identically on the regular set: matching functions with regular support then
have a nonzero trace. The route note
`notes/harris/restricted-cyclic-inputs-route.md` (R2, K6, item 5) needs this
for the lift of a generic unitary component, which is
`π₁ν^{s₁} × ⋯ × π_rν^{s_r}` with irreducible `κ`-lifts `π_a` of discrete
series (`CyclicInductionDiscreteSeriesLiftStatement`, twisted by `ν^{s_a}`
by Henniart–Herb 4.5 (b)), with the induced operator; that this product is
irreducible is not used.

## An argument without irreducibility of `π`

This module states the proposition and does not prove it. An argument:

1. *Twisted characters.* Let `G = GL_n(F)` and `G⁰ = ker(κ ∘ det)`. An
   irreducible admissible `ρ` with a nonzero `κ`-intertwiner exists only if
   `κ` has finite order (compare central characters), so `G⁰` has finite
   index. For irreducible `κ`-stable `ρ` with intertwiner `A_ρ`, the twisted
   distribution `φ ↦ tr(ρ(φ) ∘ A_ρ)` is given on the regular set `G'` by a
   locally constant function `Θ^{A_ρ}_ρ`, and these functions, for pairwise
   non-isomorphic `κ`-stable `ρ`, are linearly independent on `G'`
   (Henniart–Herb 3.9, Theorem and Corollary, printed p. 143, from
   Harish-Chandra's results for `G⁰`); in particular each is not identically
   zero on `G'`.
2. *The distinguished constituent.* Each `π_a` is `⟨a_a⟩` for a multisegment
   `a_a` (Zelevinsky's classification), and `κπ_a ≅ π_a` gives `κa_a = a_a`.
   By Zelevinsky, Proposition 8.4 (printed p. 196), `ρ₀ = ⟨a₁ + ⋯ + a_r⟩`
   occurs in `π = π₁ × ⋯ × π_r` with multiplicity one, and `ρ₀` is
   `κ`-stable since `κ(a₁ + ⋯ + a_r) = a₁ + ⋯ + a_r`.
3. *The trace on a filtration.* `π` has finite length, and the induced
   operator `A` is invertible (its inverse is built from the `A_a⁻¹`). As an
   isomorphism from `κπ` to `π` it maps the socle filtration of `π` to itself
   (twisting does not change subrepresentations), so `tr(π(φ) ∘ A)` is the sum
   of the traces on the semisimple layers. On a layer, `A` maps the isotypic
   part of type `ρ` to that of type `κρ`; the parts with `κρ ≇ ρ` contribute
   zero, and the part of a `κ`-stable `ρ` of multiplicity `μ`, isomorphic to
   `ρ ⊗ ℂ^μ` with `A = A_ρ ⊗ M`, contributes `tr(M) tr(ρ(φ) ∘ A_ρ)`. Hence on
   `G'` the twisted character of `π` is a finite linear combination of the
   `Θ^{A_ρ}_ρ` over pairwise non-isomorphic `κ`-stable constituents `ρ`, in
   which `ρ₀` has the nonzero coefficient of the invertible `1 × 1` matrix
   `M`. By step 1 this combination is not identically zero on `G'`.
4. *Test functions.* The twisted distribution of `π` is the integral against
   its twisted character, a locally integrable function that is locally
   constant on `G'` (Harish-Chandra; Henniart–Lemaire 2010, 2.7). For a point
   `γ ∈ G'` where the character is nonzero and a compact open neighbourhood
   `U ⊂ G'` of `γ` on which it is constant, the characteristic function `φ` of
   `U` has regular support and `tr(π(φ) ∘ A)` equals that value times the
   measure of `U`, which is not zero.

The argument does not use the twisted formula for induced characters, nor
any irreducibility of `π`.

## Sources

- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
  2.7, printed p. 50; 4.10, printed p. 77.
  [DOI](https://doi.org/10.1515/CRELLE.2010.059)
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  3.9, Theorem and Corollary, printed p. 143; 3.10–3.11, printed pp. 143–145.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II.
  On irreducible representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980),
  165–210. `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  Theorem 6.1 (classification) and Proposition 8.4, printed pp. 188 and 196.

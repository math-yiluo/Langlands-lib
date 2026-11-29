# Elliptic orbital integrals of coefficients from Schwartz orbital integrals

Lean module: `Langlands.BaseChange.EllipticOrbitalCoefficientContinuityReduction`, namespace
`Langlands.BaseChange`.

## The reduction statement

`EllipticOrbitalCoefficientContinuityReductionStatement.{u', uV'}` is the implication

```lean
SquareIntegrableCoefficientRapidDecayStatement.{u', uV'} →
  EllipticSchwartzOrbitalContinuityStatement.{u'} →
    EllipticOrbitalCoefficientContinuityStatement.{u', uV'}
```

between three propositions of the Library:

- `SquareIntegrableCoefficientRapidDecayStatement` (module of the same name): Waldspurger's
  Corollary III.1.2 for `GL_n(F)`, rapid decay on `ker |det|` of the coefficients of a
  representation with `IsSquareIntegrable`, measured by `minorSphericalWeight` and
  `matrixHeight`;
- `EllipticSchwartzOrbitalContinuityStatement` (module of the same name): local boundedness and
  continuity at a regular elliptic `γ` of the orbital integrals over `GL_n(F)/Z` of the functions
  in the Harish-Chandra Schwartz space (Clozel 1991, §2, Theorem 2 and Proposition 2);
- `EllipticOrbitalCoefficientContinuityStatement` (module of the same name): the same conclusion
  for the coefficient `y ↦ ℓ(π(y) v)` of an irreducible square-integrable `π`.

The universes of the field and of the representation carrier are independent; the same pair
appears in the first and third propositions.

Mathematical origin. The motivation is Clozel's proof of his Proposition 5 (ii) (Clozel 1991,
literature ID `provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`, §3,
printed pp. 109–110), which applies the local estimates for regular elliptic orbital integrals of
§2 to the coefficient of a discrete series. That coefficient itself is not in the Schwartz space
of the whole group `GL_n(F)` used here: the height of §2 (printed p. 102) is the height of the
whole group, while the absolute value of a coefficient can be constant along the centre `Z`.
For instance the trivial representation of `GL_1(F)` is square-integrable modulo the centre, and
its coefficient `f = 1` has every positive-order seminorm infinite.

The Schwartz membership used in the Lean proof comes instead from Waldspurger, *La formule de
Plancherel pour les groupes p-adiques, d'après Harish-Chandra* (2003), literature ID
`waldspurger-2003-plancherel`: Corollary III.1.2 (printed p. 263) gives the rapid decay of the
coefficients on `G¹`, and III.7 (printed p. 273) shows that for a square-integrable `ω`,
`f ∈ A(ω)` and `φ ∈ C_c(G/G¹)` the product `f φ` lies in `C(G)`. The proof below applies this
to `f` times the indicator of the determinant shell `{y : |det y| = |det γ|}`, a coset of
`G¹ = ker |det|`; this cut-off is a step added in the derivation. On that shell the orbital
functions of `f` and of the cut-off agree, so the local orbital estimates for Schwartz functions
give the conclusion for `f`. The implication isolates the two inputs: the decay statement and
the orbital statement for Schwartz functions.

## Definitions

- `centralOrbitalCoefficient h x : GL_n(F) ⧸ Z → ℂ`, for `h : GL_n(F) → ℂ` and `x ∈ GL_n(F)`,
  is the function `gZ ↦ h(g x g⁻¹)`, obtained with `Quotient.lift`: if `a⁻¹ b = z ∈ Z`, then
  `b x b⁻¹ = a z x z⁻¹ a⁻¹ = a x a⁻¹` because `z` commutes with `x`.
  `centralOrbitalCoefficient_mk` records its value at `QuotientGroup.mk g`.

## Proof of `ellipticOrbitalCoefficientContinuityReduction`

Fix the data of `EllipticOrbitalCoefficientContinuityStatement`: `F`, `0 < n`, a Haar measure
`μ` on `G ⧸ Z` for `G = GL_n(F)`, a representation `π` with `IsSquareIntegrable π` (the
irreducibility hypothesis is not used), a regular elliptic `γ`, a vector `v` and a smooth
functional `ℓ`. Put `f(y) = ℓ(π(y) v)` and `N = ker (determinantNorm F n)`, an open normal
subgroup (`isOpen_determinantNorm_ker`, `MonoidHom.normal_ker`).

1. **Cut-off.** Let `φ` be the indicator of the coset `γ N` on the discrete group `G ⧸ N`
   (`QuotientGroup.discreteTopology`); it has compact support, its support being in `{γ N}`.
   Put `f_S(y) = f(y) φ(y N)`: the coefficient on the determinant shell of `γ`, and `0`
   elsewhere.
2. **Level.** Admissibility (`IsSquareIntegrable.isAdmissible`) gives an open subgroup `K₁` fixing
   `v`, and smoothness of `ℓ` an open subgroup `K₂` fixing `ℓ` under the dual action.
   `LocalFieldTopology.generalLinear_compactOpen` gives a compact open subgroup `H` inside
   `K₁ ∩ K₂ ∩ N`. Then `f(h₁ y h₂) = ℓ(π(h₁) π(y) v) = f(y)` for `h₁, h₂ ∈ H`, using
   `π(h₂) v = v` and `ℓ ∘ π(h₁) = ℓ` (the dual action of `h₁⁻¹` fixes `ℓ`).
3. **Decay of the translates.** For `g₀ ∈ G` the functional `ℓ' = ℓ ∘ π(g₀)`, the dual action of
   `g₀⁻¹` on `ℓ`, is smooth (`smoothSubrepresentation`), and `ℓ'(π(x) v) = f(g₀ x)`. The first
   hypothesis applied to `v` and `ℓ'` gives the rapid decay of `x ↦ f(g₀ x)` on `N`.
4. **Schwartz membership.** The Library's `TranslationWeights.mul_mem_levelSubmodule` (module
   `Langlands.HarmonicAnalysis.HarishChandraSchwartz.CoefficientCutoff`, the analytic part of
   Waldspurger III.7), with the weights of `translationWeights` (module
   `Langlands.BaseChange.GeneralLinearSchwartzWeights`), the open normal `N`, `H ≤ N`, the
   bi-invariance of step 2, the decay of step 3 and the compact support of `φ`, puts `f_S` in the
   level space of `H`, hence in `schwartzSubmodule` (`levelSubmodule_le_schwartzSubmodule`).
5. **Schwartz orbital integrals.** The second hypothesis applied to `μ`, `f_S` and `γ` gives a
   family `o'` with `o' x (gZ) = f_S(g x g⁻¹)`, an open `U ∋ γ`, a bound `B` on `U` and the
   continuity at `γ` of `x ↦ ∫ o' x dμ`.
6. **Comparison on the shell.** Let `o x = centralOrbitalCoefficient f x`. If
   `|det x| = |det γ|`, then `(g x g⁻¹)⁻¹ γ ∈ N` for every `g` (the values of `|det|` lie in a
   commutative group), so `φ((g x g⁻¹) N) = 1` and `o x = o' x`.
7. **Conclusion.** Take `U' = U ∩ {x : |det x| = |det γ|}`, open because `|det|` is locally
   constant (`determinantNorm_isLocallyConstant`), and containing `γ`. On `U'` the integrability
   and the bound transfer from `o'` to `o` by step 6. The two orbital integrals agree on the
   neighbourhood `U'` of `γ` and at `γ`, so `Tendsto.congr'` transfers the continuity.

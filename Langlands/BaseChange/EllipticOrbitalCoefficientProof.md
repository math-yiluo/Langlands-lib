# Proof of `EllipticOrbitalCoefficientStatement`

Lean module: `Langlands.BaseChange.EllipticOrbitalCoefficientProof`. The module proves

`theorem ellipticOrbitalCoefficient : EllipticOrbitalCoefficientStatement.{u, uV}`

This is the proposition of `Langlands.BaseChange.EllipticOrbitalCoefficientStatement`, with
independent universes `u` of the field and `uV` of the representation space. Let `F` be a
characteristic-zero nonarchimedean local field, `0 < n`, `μ` a Haar measure on `GL_n(F) ⧸ Z`,
and `π` an irreducible representation of `GL_n(F)` with `IsSquareIntegrable π` and formal
degree `d` for `μ`. Let `γ` be a regular elliptic element at which the character of `π` has the
value `c`, `v` a vector and `ℓ` a smooth functional. Then the function
`gZ ↦ ℓ(π(g γ g⁻¹) v)` is `μ`-integrable and its integral is `d⁻¹ ℓ(v) c`. This is Clozel's
Proposition 5 (ii) for `GL_n` (Laurent Clozel, *Invariant harmonic analysis on the Schwartz
space of a reductive p-adic group*, Progr. Math. 101 (1991), §3, printed pp. 108–110; literature
ID `provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`).

## Proof

The theorem applies one result of the Library to another:

`ellipticOrbitalCoefficient_of_continuity ellipticOrbitalCoefficientContinuity`.

1. **Analytic input.** `ellipticOrbitalCoefficientContinuity` (module
   `Langlands.BaseChange.EllipticOrbitalCoefficientContinuityProof`) proves
   `EllipticOrbitalCoefficientContinuityStatement.{u, uV}`. It gives a family `o x` of functions
   on `GL_n(F) ⧸ Z` with `o x (gZ) = ℓ(π(g x g⁻¹) v)`, an open neighbourhood `U` of `γ` and a
   bound `B`. Every `o x` with `x ∈ U` is integrable with `∫ |o x| dμ ≤ B`, and
   `x ↦ ∫ o x dμ` is continuous at `γ`.
2. **Averaging argument.** `ellipticOrbitalCoefficient_of_continuity` (module
   `Langlands.BaseChange.OrbitalCoefficientAverage`) proves that this proposition implies
   `EllipticOrbitalCoefficientStatement.{u, uV}`. It takes `o γ` as the orbital function, which
   is integrable because `γ ∈ U`. Its integral is computed by
   `integral_orbitalCoefficient_eq_of_tendsto_generalLinear`, which follows Clozel's proof
   (printed pp. 109–110). Lemma 2 there, a consequence of the Schur orthogonality relations,
   gives `∫_{G/Z} ℓ(π(g) π(f) π(g)⁻¹ v) dμ = d⁻¹ ℓ(v) Θ_π(f)` for a test function `f`
   (`exists_integrable_conjugatedTraceCoefficient`). For `f` the characteristic function of a
   small compact open neighbourhood `K` of `γ` inside `U`, the bound `B` makes the kernel
   `(gZ, x) ↦ f(x) ℓ(π(g x g⁻¹) v)` integrable, and Fubini's theorem gives
   `ℓ(v) c μG(K) = d ∫_K O dμG`, where `O(x) = ∫ o x dμ`. The character has the value `c` on
   `K`. Continuity of `O` at `γ` then shows `O(γ) = d⁻¹ ℓ(v) c`. Clozel uses local constancy of
   the orbital integrals near `γ` at this step; the Lean proof uses the weaker continuity at
   `γ` with an `ε`-argument. The page of `Langlands.BaseChange.OrbitalCoefficientAverage`
   describes each step.

Here `μG` is a Haar measure on `GL_n(F)`. The theorem
`integral_orbitalCoefficient_eq_of_tendsto_generalLinear` uses only that `π` is admissible,
with the formal degree and character value of the hypotheses. Square-integrability and
irreducibility enter through the first step.
Both results are applied at the universes `u` and `uV` of the target.

# The elliptic part of the trace of a square-integrable coefficient of `GL_n`, proof

Lean module `Langlands.BaseChange.EllipticCoefficientTraceProof`.

The theorem `ellipticCoefficientTrace` proves `EllipticCoefficientTraceStatement.{u, uV}`
(module `Langlands.BaseChange.EllipticCoefficientTraceStatement`), with independent universes
`u` for the field and `uV` for the representation spaces. Let `F` be a nonarchimedean local
field of characteristic zero, let `n > 0`, and let `G = GL_n(F)` with center `Z`, the quotient
`G / Z` carrying its Borel σ-algebra (`centralQuotientMeasurableSpace`). Let `ρ` and `π` be
irreducible representations of `G`, square-integrable modulo `Z`, with the same unitary
central character. Let `d` be the formal degree of `π` for a Haar measure `μ` on `G / Z`, and
let `Θρ` be the character values of `ρ` on the regular elliptic set. For every vector `v` and
smooth functional `ℓ` of `π`, the function equal to `Θρ(g) conj ℓ(π(g) v)` at regular elliptic
`g` and to `0` elsewhere descends to `G / Z` and is `μ`-integrable. Its integral is
`d⁻¹ conj ℓ(v)` if `ρ ≅ π` and `0` otherwise.

## The proof

The proof is a composition of Library theorems, in four steps.

1. `characterLocalIntegrability_of_twisted` (module
   `Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction`) derives
   `CharacterLocalIntegrabilityStatement` from `TwistedCharacterLocalIntegrabilityStatement`,
   which `twistedCharacterLocalIntegrability` (module
   `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`) proves. This supplies a
   function `Θ` that represents the distribution character of `ρ` (`IsCharacterFunction`) and
   is locally constant near each regular semisimple point.
2. `squareIntegrableCoefficientProductAbsoluteConvergenceReduction` (module
   `Langlands.BaseChange.CoefficientProductAbsoluteConvergenceReduction`) derives
   `SquareIntegrableCoefficientProductAbsoluteConvergenceStatement` from two estimates.
   - The character bound `SquareIntegrableCharacterDiscriminantBoundStatement` is proved by
     `squareIntegrableCharacterDiscriminantBound` (module
     `Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBound`). It gives a constant
     `C` with `‖c‖ · |D(g)|^{1/2} ≤ C` for every regular semisimple `g` and every character
     value `c` of `ρ` at `g`, where `D` is `weylDiscriminant` (Clozel 1991, Proposition 4
     with `r = 0`).
   - Weighted coefficient integrability `SquareIntegrableCoefficientDiscriminantIntegrabilityStatement`
     is proved by `squareIntegrableCoefficientDiscriminantIntegrability` (module
     `Langlands.BaseChange.SquareIntegrableCoefficientDiscriminantIntegrability`). It says
     that every coefficient `g ↦ ℓ(π(g) v)` of `π` is integrable against `|D(g)|^{-1/2}` on
     the window `0 ≤ ord(det g) < n`, for every Haar measure on `GL_n(F)` (the coefficient
     form of Clozel's Corollary 3 to Theorem 2).

   On the regular set the product is dominated by
   `C · |D(g)|^{-1/2} ‖ℓ(π(g) v)‖`, and the regular extension of the character is zero
   elsewhere. The determinant-window comparison transfers integrability of the product to the
   given Haar measure on `G / Z`.
3. `squareIntegrableCoefficientCharacterFormulaReduction` (module
   `Langlands.BaseChange.CoefficientCharacterFormulaReduction`) combines character density and
   absolute convergence into `SquareIntegrableCoefficientCharacterFormulaStatement`.
   The shared unitary central character lets the product `Ψ(gZ) = Θ(g) conj ℓ(π(g) v)`
   descend to `G / Z`. Let `H` be a compact open subgroup fixing `v` and `e_H` the normalized
   indicator of `H` for an auxiliary Haar measure `ν` on `G`. The averaging theorem
   `integral_character_mul_star_coefficient_eq_integral_traceCoefficient` (module
   `Langlands.BaseChange.CoefficientCharacterAveraging`) replaces only the character factor.
   Since `Θ` represents the distribution character, the trace coefficient
   `ψ^ρ_H(g) = trace(e_H ρ(g) e_H)` equals the right average `∫ e_H(k) Θ(gk) dν(k)`.
   Since `π(k) v = v` for `k ∈ H`, this gives
   `ψ^ρ_H(g) conj ℓ(π(g) v) = ∫ e_H(k) Ψ(gZ · kZ) dν(k)`. Fubini, right invariance of `μ` and
   `∫ e_H dν = 1` then give `∫ Ψ dμ = ∫ T dμ`, where `T(gZ) = ψ^ρ_H(g) conj ℓ(π(g) v)`. The
   conjugate coefficient of `π` appears in both integrals, which are taken for the same
   measure `μ`.
4. `ellipticCoefficientTraceReduction` (module
   `Langlands.BaseChange.EllipticCoefficientTraceReduction`) derives
   `EllipticCoefficientTraceStatement` from the character formula and from
   `squareIntegrableCoefficientNonellipticVanishing` (module
   `Langlands.BaseChange.SquareIntegrableCoefficientNonellipticVanishing`).
   It uses `exists_integral_traceCoefficient_mul_star_coefficient` to evaluate
   `∫ ψ^ρ_H(g) conj ℓ(π(g) v) dμ` by Schur orthogonality as `d⁻¹ conj ℓ(v)` if `ρ ≅ π` and `0` otherwise, with `d` relative to the same
   quotient Haar measure.
   Subtracting the integrable nonelliptic part, whose integral vanishes, leaves the integral
   unchanged. Uniqueness of the local character value identifies the remaining elliptic
   values with the supplied values `Θρ`.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in Barker and Sally (eds.), *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991). The absolute convergence estimates are Corollary 3 to Theorem 2,
printed p. 106 (PDF p. 117), and §3, Proposition 4 and Corollary 4, printed pp. 107–108
(PDF pp. 118–119). The nonelliptic vanishing and the coefficient trace calculation come
from Proposition 5 (i), printed pp. 108–109 (PDF pp. 119–120), and formula (3.1) and the
central-character extension in the proof of Theorem 3, printed pp. 110–111 (PDF pp. 121–122).

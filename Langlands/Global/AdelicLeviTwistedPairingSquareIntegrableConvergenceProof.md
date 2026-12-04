# Convergence of the Levi integral of square-integrable forms near `ω = 0`: proof

Module `Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableConvergenceProof`, namespace
`Langlands.Global.ArthurTruncation`.

## Statements

* `leviTwistedTruncatedInnerProductSquareIntegrableConvergence_of_rapidDecay`:
  `RelativeTruncationRapidDecayStatement →
  LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`.
* `leviTwistedTruncatedInnerProductSquareIntegrableConvergence`:
  `LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`, the first theorem
  applied to `relativeTruncationRapidDecay` of the module
  `Langlands.Global.AdelicRelativeTruncationRapidDecayProof`.

The conclusion is the proposition of the module
`Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableConvergenceStatement`: for a connected
reductive group `G` over a number field with maximal split torus, generic cocharacter, reflection
data and a maximal compact subgroup `K` as in
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, there is a threshold `c₀` such that
for every standard parabolic subgroup `Q`, all square-integrable inducing forms `φ`, `ψ ∈ 𝒜²_Q`
(`IsSquareIntegrableInducedForm`) and every `T ∈ 𝔞_0` with `α(T) > c₀` for all simple roots `α`,
there is a set `W ∋ 0` of parameters `ω ∈ 𝔞_{0,ℂ}^*`, open in every system of linear
coordinates, on which the integrands of the Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` with the central exponents `x = x' = ρ_Q` are integrable
(`IsLeviTwistedTruncatedInnerProductConvergent`).

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011,
§5.2, p.320) states this convergence and gives no proof. It rests on the exponents of the constant
terms of square-integrable forms. Lapid normalizes exponents by the half modulus (§2, (1), p.311):
an exponent `λ` of the ordinary action of the split component `A_R` is `λ = μ + ρ_R`, with a
normalized exponent `μ`. For the square-integrable inducing forms of `A²_Q`, every normalized
exponent along `R ⊊ Q` has real part `∑_{α ∈ Δ_R^Q} c_α α` with all `c_α < 0`. This is the
necessity direction of Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series*, 1995,
I.4.11, printed p.74 (proof pp.74–77), which is stated for automorphic forms with a unitary
central character and square integrability modulo the centre (I.2.5, p.26); Lapid applies it to
the forms of `A²_P` in the proof of Lemma 6 (2011, §6, p.322). The ordinary exponents `λ`
themselves need not have negative real parts: the constant function on `SL_2(F) \ SL_2(𝔸)` has
ordinary exponent `0` along the Borel subgroup and normalized exponent `−ρ = −α/2`. The Library
does not formalize I.4.11. For the forms of `IsSquareIntegrableInducedForm`, the theorem
`hasNegativeRelativeExponentCoefficients_of_squareIntegrable` of the module
`Langlands.Global.AdelicSquareIntegrableConstantTermOrbits` proves the signs: if `φ ∈ A²_I` and
`Q ⊊ I`, every normalized exponent `μ` with a nonzero component in an exponent decomposition of
the constant term `φ_Q` has strictly negative coefficients on the simple roots of `M_I` outside
`M_Q` (`HasNegativeRelativeExponentCoefficients`). Through
`exists_polynomialOrbits_constantTerm_of_squareIntegrable` of the same module and
`exists_interpolation_relativeTruncation_of_squareIntegrable` of the module
`Langlands.Global.AdelicLeviPairingSquareIntegrableKernel`, these signs give the exponents
`D_β < 0` used in the proof below.

The hypothesis of the first theorem is the rapid decay of relatively truncated forms on Siegel
sets (Arthur, *An introduction to the trace formula*, 2005, Proposition 13.2(a), printed p.71,
for the Levi subgroups), the proposition of the module
`Langlands.Global.AdelicRelativeTruncationRapidDecayStatement`. It is proved in the module
`Langlands.Global.AdelicRelativeTruncationRapidDecayProof`, which this module imports for the
second theorem.

## Proof of the implication

The threshold `c₀` is the one of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`, which turns the hypothesis into
the bounds of `Λ^{T,R}φ'` at translates of positive torus points for all standard parabolic
subgroups `R` and automorphic forms `φ'` on `U_R(𝔸) M_R(F) \ G(𝔸)`.

Let `SQ = Δ_0^Q`. The Levi integral is the sum, over the subsets `SR ⊆ SQ`, of the integrals of
the `R`-terms, `Δ_0^R = SR`.

* For `SR ≠ SQ`, `exists_integrable_leviPairing_of_squareIntegrable` of the module
  `Langlands.Global.AdelicLeviPairingSquareIntegrableKernel` gives `ε_R > 0` and a finite set
  `S_{v,R} ⊆ 𝔞_0` such that the `R`-term is integrable for every `ω` with
  `|Re ⟨ω, v⟩| ≤ ε_R` for all `v ∈ S_{v,R}`. The statement is applied to the set of characters
  `J = SQ`, which is the index set of `Q` in the canonical standard parabolic family
  (`finsetIndex_val_eq`), and to `λ = −(ρ_Q + ρ̄_Q)`.
* For `SR = SQ`, `integrable_leviPairing_self_of_eq` gives integrability for every `ω`. This
  uses only that `φ` and `ψ` are automorphic on `U_Q(𝔸) M_Q(F) \ G(𝔸)`. The exponential factor
  of the `Q`-term is `e^{ω(H_Q − H_Q)} = 1`, so the term is the same function for every `ω`. By
  `exists_integrable_leviPairing_of_eq` of the module
  `Langlands.Global.AdelicLeviTwistedPairingConvergence` it is integrable when `Re ⟨ω, α^∨⟩` is
  sufficiently negative for all simple roots `α`, and `negativeCorootParameters_nonempty` gives
  such an `ω`.

The set `W` is the set of all `ω` with `|Re ⟨ω, v⟩| < ε_R` for all `SR ⊊ SQ` and all
`v ∈ S_{v,R}`. It contains `0`. Its preimage under a linear coordinate system
`c : ℂ^m ≃ (𝔞_0 → ℂ)` is a finite intersection of the sets `{z : |Re (c z)(v)| < ε_R}`, which are
open because `z ↦ (c z)(v)` is a linear form on `ℂ^m`. On `W` every term is integrable; the
integrands agree with `leviTwistedPairingIntegrand` after reordering the factors.

## Remarks

* The set `W` depends on `φ`, `ψ`, `T` and the weight; the statement asks for no uniformity.
* The proposition does not assert the value of the integral at `ω = 0`.

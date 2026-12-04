# Parameter twists in the Levi integral

Module `Langlands.Global.AdelicLeviTwistedPairingParameterTwist`, namespace
`Langlands.Global.ArthurTruncation`.

Let `Q` be the standard parabolic subgroup with `Δ_0^Q = SQ ⊆ Δ_0`, `K` a compact subgroup of
`G(𝔸)` with `Q(𝔸)K = G(𝔸)` (`hKQ : IsIwasawaCompact (Standard.parabolicHom i ν SQ) K`), and
`H_Q = hKQ.height` its Iwasawa height. For `λ ∈ X^*(Q) ⊗ ℂ` the twist of a function `φ` on
`G(𝔸)` is `φ_λ(g) = φ(g) e^{⟨λ, H_Q(g)⟩}` (the Library's `IsIwasawaCompact.parameterTwist`, with
`e^{⟨λ, H_Q(g)⟩} = hKQ.heightPower λ g`).

The module shows that the Levi integral `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` of the Library's
`leviTwistedTruncatedInnerProduct` does not change when `φ`, `ψ` are replaced by `φ_λ`, `ψ_{λ'}`
and the exponents `x`, `x'` of its integrand by `λ + x`, `λ' + x'`. This is an elementary
comparison between the twisted and untwisted forms of the Library integral, not stated separately
in the literature. It identifies, for square-integrable forms, the regularized Levi integral of the twisted forms
`(hK S).parameterTwist φ λ`, `(hK S).parameterTwist ψ λ'` with exponents `λ + ρ_Q`, `λ' + ρ_Q` (the
form of the statement `LeviRegularizedTruncatedInnerProductSquareIntegrableStatement`) with that of
the untwisted forms with exponents `ρ_Q`, `ρ_Q`. Lapid (2011, §5.2, printed p. 320) defines the
integral `I^{M_Q}` over the norm-one quotient of the Levi and its regularized value for
square-integrable forms, and works with untwisted forms throughout.

## Complex parameters

The computation uses two published identities for `m^λ = parameterPower λ m`:
`StandardParabolicFamily.conj_parameterPower` (`conj (m^λ) = m^{λ̄}`, with `λ̄ = parameterConj λ`,
module `AdelicRelativeTruncationSplitOrbit`) and `InducedInnerProductIntegrable.parameterPower_add`
(`m^{λ + μ} = m^λ m^μ`, module `AdelicInducedInnerProductIntegrable`).

## Heights

Here `SQ ⊆ Δ_0` is a set (`hSQ`) and `hKQ` as above.

- `heightPower_eq_toCharacterDual`: `e^{⟨λ, H_Q(g)⟩}` equals `e^{⟨λ, H_0(g)|_{X^*(Q)}⟩}`, with
  `H_0 = height hi hK hρ` the height of the minimal parabolic subgroup. This is the Library's
  `toCharacterDual_height` (`H_Q` is the image of `H_0` under the map dual to restriction of
  characters), using that `IsIwasawaCompact` is a proposition, so `hKQ` agrees with the instance
  `isIwasawaCompact_standard` used there.
- `heightPower_radical_mul`: `e^{⟨λ, H_Q(n g)⟩} = e^{⟨λ, H_Q(g)⟩}` for `n` in the adelic points of
  the unipotent radical of any standard parabolic subgroup (Library
  `Idempotence.height_radical_mul`: these radicals lie in that of the minimal parabolic subgroup,
  which preserves `H_0`).
- `heightPower_parabolicRational_mul`: `e^{⟨λ, H_Q(r g)⟩} = e^{⟨λ, H_Q(g)⟩}` for `r` in the image
  of `R(F)`, `R ⊆ Q` (`Δ_0^R = SR ⊆ SQ`). By `parabolicRationalImage_mono`, `r` lies in the image of
  `Q(F)`, and `H_Q` is invariant under `Q(F)` (`IsIwasawaCompact.height_rational_mul`: rational
  characters are trivial on rational points by the product formula).
- `constantTerm_parameterTwist`: the constant term along a standard parabolic subgroup
  commutes with the twist, `(φ_λ)_{P'}(y) = φ_{P'}(y) e^{⟨λ, H_Q(y)⟩}`: the factor
  `e^{⟨λ, H_Q(n y)⟩} = e^{⟨λ, H_Q(y)⟩}` comes out of the integral over the unipotent radical.
- `relativeTruncation_parameterTwist`: for `R ⊆ Q` (`SR ⊆ SQ`), the relative truncation of the
  Library's `relativeTruncation` satisfies
  `Λ^{T,R}(φ_λ)(g) = Λ^{T,R}φ(g) · e^{⟨λ, H_Q(g)⟩}`. Each term of `Λ^{T,R}` is a sum over
  `δ ∈ R'(F) \ R(F)` (`R' ⊆ R`) of `φ_{R'}(δ g)` times a cutoff; by the previous item
  `(φ_λ)_{R'}(δ g) = φ_{R'}(δ g) e^{⟨λ, H_Q(δ g)⟩}`, and `e^{⟨λ, H_Q(δ g)⟩} = e^{⟨λ, H_Q(g)⟩}`
  since `δ ∈ R(F)` (Library `coe_mem_parabolicRationalImage` and the previous item). The common
  factor comes out of the unconditional sums (`tsum_mul_right`, which holds also when a sum does
  not converge).

## The Levi integrand

Here `SQ` is a finite set with `SQ ⊆ Δ_0` and `m ∈ M_Q(𝔸)`, read in `Q(𝔸)` as `q` and in `G(𝔸)`
through the parabolic embedding.

- `leviTwistedPairingIntegrand_parameterTwist`: for `R ⊆ Q`, `k ∈ K`, `m ∈ M_Q(𝔸)`, complex
  parameters `x₀`, `x₀'`, `λ`, `λ'` of `Q` and every `ω`,
  `leviTwistedPairingIntegrand … (λ + x₀) (λ' + x₀') ω φ_λ ψ_{λ'} k m =
  leviTwistedPairingIntegrand … x₀ x₀' ω φ ψ k m`.
  Proof. For `g = q k`, `H_Q(g) = H_Q(q)` is the logarithm of `q` (`IsIwasawaCompact.height_eq`),
  so `e^{⟨μ, H_Q(q k)⟩} = q^μ` for every `μ`. By `relativeTruncation_parameterTwist` the two
  truncations contribute the factors `q^λ` and `conj (q^{λ'}) = q^{λ̄'}`
  (`conj_parameterPower`), and by `parameterPower_add`
  `q^{−(λ + x₀ + conj(λ' + x₀'))} q^λ q^{λ̄'} = q^{−(x₀ + x̄₀')}`; the weight `β`, the factor
  `e^{ω(H_R − H_Q)}` and the cutoff `τ_R^Q` do not depend on `φ`, `ψ`, `x`, `x'`.

Consequences, for every measure `μM` on `M_Q(𝔸)`, `T`, basis `e`, weight `β`, and with
`φ_λ = hKQ.parameterTwist φ λ`, `ψ_{λ'} = hKQ.parameterTwist ψ λ'`:

- `leviTwistedTruncatedInnerProduct_parameterTwist`: the Levi integrals
  (`leviTwistedTruncatedInnerProduct`) of `(λ + x₀, λ' + x₀', φ_λ, ψ_{λ'})` and of `(x₀, x₀', φ, ψ)`
  are equal at every `ω`, since all their `R`-integrands are (`R ⊆ Q` by `Finset.mem_powerset`).
- `isLeviTwistedTruncatedInnerProductConvergent_parameterTwist_iff`: one converges
  (`IsLeviTwistedTruncatedInnerProductConvergent`) at `ω` exactly when the other does.
- `hasRegularizedLeviTruncatedInnerProduct_parameterTwist_iff`: `v` is a regularized value at
  `ω₀` (`HasRegularizedLeviTruncatedInnerProduct`) of the one exactly when it is of the other.
- `regularizedLeviTruncatedInnerProduct_parameterTwist`: the regularized values
  (`regularizedLeviTruncatedInnerProduct`) agree.

## Regularized values of twisted data

- `hasRegularizedLeviTruncatedInnerProduct_parameterTwist_of_convergent`: for `SQ ⊆ Δ_0`
  (`simpleFinset`) and an s-finite `μM`, if the continuation of the Levi integral of
  `(x₀, x₀', φ, ψ)` has a value at some point `ω₁` and its integrals converge absolutely on a set
  `W ∋ ω₀` open in every complex linear coordinate system, then the value at `ω₀` of the integral
  of `(x₀, x₀', φ, ψ)` is a regularized value at `ω₀` of the Levi integral of
  `(λ + x₀, λ' + x₀', φ_λ, ψ_{λ'})`. Proof: `hasRegularizedLeviTruncatedInnerProduct_of_convergent`
  of the module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasic` (holomorphy of
  the Levi integral on its convex region of convergence and uniqueness of continuation) for the
  untwisted data, transported by `hasRegularizedLeviTruncatedInnerProduct_parameterTwist_iff`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), §5.2, printed p.320, for the Levi integrals `I^{M_Q}`; the twist
computation itself is elementary and is carried out here from the definitions.

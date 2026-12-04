# The `Q`-term of Lapid's twisted integral for a pair of isotypic forms

Module `Langlands.Global.AdelicTwistedPairingQTerm`, namespace
`Langlands.Global.ArthurTruncation`.

Let `Q ⊆ P` be standard parabolic subgroups of the canonical standard parabolic family
(`Δ_0^Q = SQ ⊆ SP = Δ_0^P`). For automorphic forms `ϕ`, `ψ` on `Q(F) U_Q(𝔸) \ G(𝔸)` with pure
exponents `κ`, `κ'` along the split component `A_Q`, the module
`Langlands.Global.AdelicTwistedPairingConeTerm` defines the closed form `pairTermValue` of the
`Q`-term of Lapid's `ω`-twisted integral `I_P(ϕ, ψ, τ̂_P, T, ω)` (Lapid 2011, §5.2, p.320). This
module proves that the closed form is the `Q`-term on a region of convergence and that it is
polynomial exponential in `T`, as needed for Lapid's Lemma 5 (2) (p.321). The two inputs are
stated as hypotheses; the module does not prove them:

* `LeviElevenAt SQ rho hsmooth Kinf c₁ b n l`: the conclusion of
  `RelativeTruncatedInnerProductPolyExpStatement` (Lapid's formula (11) for the Levi subgroup
  `M_Q`) for the parabolic `Q`, the canonical Haar measure of `M_Q(𝔸)¹`, the threshold `c₁` and
  the bounds `b`, `n`, `l`;
* `RelativeDecayAt SQ rho hsmooth Kinf c₂`: the conclusion of
  `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (rapid decay of `Λ^{T,Q}φ'` on
  Siegel sets for `T` beyond `c₂`), which follows from `RelativeTruncationRapidDecayStatement`.

## Results

* `pairTerm_convergent`. Let `ϕ`, `ψ` be automorphic on `Q(F) U_Q(𝔸) \ G(𝔸)` whose constant terms
  along `Q` are sums of functions with polynomial orbits of degree at most `n` for the exponents
  `κ`, `κ'` (`HasPolynomialOrbit`), let `(node_r, Q_r, R_r)` be closed-form data of degree `2n`
  for the cone of the `Q`-term, let `μ₁` be a Haar measure of `G(𝔸)¹`, assume
  `RelativeDecayAt … c₀` and let `T` satisfy `α(T) > c₀` for all simple roots `α`. Then there is
  `C ≥ 0` such that for every `ω` with `Re ⟨ω, α^∨⟩ < −C` for all simple `α`
  (`negativeCorootParameters`):
  - `splitPairing … T ϕ ψ x` is integrable on `M_Q(𝔸)¹ × K` for every `x`;
  - the integrand of the `Q`-term is integrable on `Q(F) \ G(𝔸)¹` for the quotient measure of
    `μ₁`;
  - its integral is `haarScalarFactor μ₁ haar • pairTermValue … (coneTermConstant …) κ κ' ϕ ψ ω T`.

  Proof. `exists_integrable_twistedPairingIntegrand_of_automorphicOn` gives the integrability for
  the quotient measures of `μ₁` and of the canonical Haar measure beyond constants `C₁`, `C₂`.
  With `C₃ = ∑_α |Re twistedPairingConeExponent 0 (κ + conj κ' − 2ρ_Q)(e_α)|` and `C = max(C₁, C₂, C₃)`,
  `re_twistedPairingConeExponent_coneEdge_pos` gives `Re λ(u_j) > 0` for the vectors
  `u_j = coneEdge j`, so `Re λ` is negative on every generating ray `−u_j` of the cone.
  The relative truncations have pure exponents (`exists_pureOrbit_relativeTruncation`), so
  `twistedPairing_coneTerm_spec` applies to the Haar quotient, and
  `integral_parabolicNormOneQuotientMeasure_eq` passes to the quotient measure of `μ₁`.

* `pairTerm_isPolyExpWithin`. Let `ϕ`, `ψ` be automorphic on `Q(F) U_Q(𝔸) \ G(𝔸)` with constant
  terms `ϕ_S = ∑_{j < k_S} f_{S,j}`, `ψ_S = ∑_{j < k'_S} f'_{S,j}` along the standard `S ⊆ Q`
  (`k_S, k'_S ≤ b`, polynomial orbits of degree at most `n` for exponents `λ_{S,j}`, `λ'_{S,j}`),
  assume `LeviElevenAt … c₀ b n l₁`, and assume that `splitPairing … T ϕ ψ x` is integrable for
  all `x` and all `T` beyond `c₀`. Let the functions `Q_r` be polynomial of degree at most `2n`.
  Then for every `ω` there is a function `p` in
  `PE_{≤ |ρ| · (|𝒫| b² (l₁ + 1)) · (2n + 1)}(λ_ω ∘ t + A)` with `pairTermValue … ω T = p(T)` for all
  `T` beyond `c₀`. Here `𝒫` is the set of standard parabolic subgroups, `A` is the set of the
  exponents `relativeTruncatedInnerProductExponent SQ S λ_{S,j} λ'_{S,j'}` of formula (11),
  `λ_ω = twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q)` and `t = weightCoordinates`.

  Proof. Enumerate `A` by the finite type of the triples `(S ⊆ Q, j, j')`; it has at most
  `|𝒫| b²` elements. By `LeviElevenAt`, for every `g` the integral over `M_Q(F) \ M_Q(𝔸)¹` at `g`
  agrees beyond `c₀` with an element of the finite-dimensional space `polyExpSpace` of
  exponential polynomials with these exponents and degrees at most `l₁`
  (`mem_polyExpSpace_of_isPolyExpWithin`). By `exists_mem_eq_integral_splitPairing` the same holds
  for the integral of `splitPairing` at each node, and
  `isPolyExpWithin_of_mem_polyExpSpace` returns to `PE_{≤ |𝒫| b² (l₁ + 1)}(A)`. Then
  `exists_isPolyExpWithin_pairTermValue` applies.

## The `Q`-term for general forms on the level of `Q`

* `restrictedLabels SQ k lam`: the finite set of the restrictions `λ_{Q,j}|_{𝔞_Q}`, `j < k_Q`
  (`nestedExponentRestrict`).
* `qRegularSet SQ hSQ SP k k' lam lam'`: the intersection of the sets
  `coneRegularSet SP (κ + conj κ' − 2ρ_Q)` over the restricted labels `κ`, `κ'` of the two
  families; it is open and dense in linear coordinates (`isOpenDenseInCoordinates_qRegularSet`,
  from `IsOpenDenseInCoordinates.iInter`) and contained in each of them (`qRegularSet_subset`).
* `exists_qTerm`. Let `Q ⊆ P`, let `μ₁` be a Haar measure of `G(𝔸)¹`, assume
  `RelativeDecayAt … c₀` and `LeviElevenAt … c₀ b n l₁`, and let `(node_r, Q_r, R_r)`, `r ∈ ρ`, be
  closed-form data of degree `2n` for the cone of the `Q`-term. Let `ϕ`, `ψ` be automorphic on
  `Q(F) U_Q(𝔸) \ G(𝔸)` with `ϕ = ∑_j f_{Q,j}`, `ψ = ∑_j f'_{Q,j}` and constant terms
  `ϕ_S = ∑_{j < k_S} f_{S,j}`, `ψ_S = ∑_{j < k'_S} f'_{S,j}` along the standard `S ⊆ Q`, where
  `k_S, k'_S ≤ b` and `f_{S,j}`, `f'_{S,j}` have polynomial orbits of degree at most `n` for the
  exponents `λ_{S,j}`, `λ'_{S,j}`. Then there is a function `M(ω, T)` such that
  1. for every `T`, `ω ↦ M(ω, T)` is meromorphic in linear coordinates with domain of holomorphy
     `qRegularSet`;
  2. for every `T` with `α(T) > c₀` for all simple `α` there is `C ≥ 0` such that for
     `Re ⟨ω, α^∨⟩ < −C` the integrand of the `Q`-term of `I_P(ϕ, ψ, τ̂_P, T, ω)` is integrable on
     `Q(F) \ G(𝔸)¹` for the quotient measure of `μ₁`, with integral `M(ω, T)`;
  3. for every `ω` there is `p ∈ PE_{≤ b² |ρ| (|𝒫| b² (l₁ + 1)) (2n + 1)}(A_ω)` with
     `M(ω, T) = p(T)` for all `T` beyond `c₀`, where `A_ω` is the set of the forms
     `T ↦ ω(T_Q − T_G) + ⟨λ_{S,j} + conj λ'_{S,j'} − 2ρ_S, (T − T_G)_S⟩` for `S ⊆ Q`
     (`truncatedInnerProductExponent`).

  Proof. `StandardParabolicFamily.exists_isotypicDecomposition` writes `ϕ = ∑_κ ϕ^κ`,
  `ψ = ∑_{κ'} ψ^{κ'}` over the restricted labels, with `ϕ^κ`, `ψ^{κ'}` automorphic on the level of
  `Q`, of pure exponents `κ`, `κ'` along `Q`, and with constant-term expansions whose exponents
  restrict to `κ`, `κ'`. Put
  `M(ω, T) = ∑_{κ, κ'} pairTermValue … κ κ' ϕ^κ ψ^{κ'} ω T · haarScalarFactor μ₁ haar`.
  Statement 1 follows from `isMeromorphicInCoordinatesOn_pairTermValue`. For 2, the integrand is
  additive in both forms (`twistedPairingIntegrand_finsetSum`), each pair converges beyond a
  constant `C_{κκ'}` with integral given by `pairTerm_convergent`, and `C = ∑ C_{κκ'}`. For 3,
  `pairTerm_isPolyExpWithin` applies to each pair (the integrability of `splitPairing` comes from
  `pairTerm_convergent` at one point of the region, which is nonempty), and the exponents
  `twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q) ∘ t + relativeTruncatedInnerProductExponent SQ S λ λ'` with
  `λ|_{𝔞_Q} = κ`, `λ'|_{𝔞_Q} = κ'` are elements of `A_ω` by
  `twistedPairingConeExponent_comp_weightCoordinates_add`.

## Forms on the level of `P` and the singular hyperplanes

* `exists_qTerm_of_automorphicOn`: the conclusion of `exists_qTerm` for automorphic forms `φ`, `ψ`
  on `P(F) U_P(𝔸) \ G(𝔸)` with constant-term expansions along the standard `S ⊆ P` (and a closed
  matrix embedding `rho`). The constant terms `φ_Q`, `ψ_Q` are automorphic on the level of `Q`
  (Library theorem `constantTermAutomorphy`), their constant terms along `S ⊆ Q` are those of
  `φ`, `ψ` (`constantTerm_constantTerm_of_le_of_rationalParabolicInvariant`), `φ_Q = ∑_j f_{Q,j}`
  is the hypothesis at `S = Q`, and the integrand of the `Q`-term of `φ`, `ψ` is that of
  `φ_Q`, `ψ_Q` (`twistedPairingIntegrand_familyConstantTerm`).
* `qHyperplanes SQ hSQ SP k k' lam lam'`: the finite set of the pairs
  `(v(u_j), −twistedPairingConeExponent 0 (κ + conj κ' − 2ρ_Q)(u_j))` for the restricted labels `κ`, `κ'` and
  the vectors `u_j = coneEdge j`, the negatives of the generating rays of the cone of the `Q`-term. `qHyperplanes_fst_ne_zero`: the directions
  `v(u_j)` are nonzero. `mem_qRegularSet_of_forall_ne`: if `ω₀(X) ≠ z` for all `(X, z)` in this
  set, then `ω₀ ∈ qRegularSet`.

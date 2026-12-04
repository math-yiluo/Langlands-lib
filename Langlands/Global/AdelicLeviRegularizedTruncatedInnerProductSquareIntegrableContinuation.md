# A value of the continuation of the Levi integral of square-integrable forms

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableContinuation`.

## Mathematical content

Let `Q` be a standard parabolic subgroup and `φ`, `ψ ∈ A^2_Q` square-integrable forms
(`IsSquareIntegrableInducedForm`), on which the split centre `A_Q` acts by the exponent
`ρ_Q = halfModulusParameter`. Lapid (2011, §5.2, p.320) uses the meromorphic continuation in `ω`
of the integral `I(φ, ψ, T, ω)` over `M_Q`, here the Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` weighted by `β` (`leviTwistedTruncatedInnerProduct`). In
the Library the continuation is the predicate `HasRegularizedLeviTruncatedInnerProduct`. It holds
only if the Levi integral, holomorphic where it converges absolutely, continues to a meromorphic
function with a dense domain. Absolute convergence near `ω = 0` alone does not give this.

The main theorem gets a value of this continuation at some point from two propositions:

- `RegularizedTruncatedInnerProductPolyExpStatement`, Lapid's Lemma 5 (2) (p.321): for forms whose
  constant terms are finite sums of polynomial orbits, the continuation of `I_Q` has a value at
  every `ω₀` off a finite set of affine hyperplanes;
- `LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`: the Levi integral of
  forms in `A^2_Q` with the exponents `x = x' = ρ_Q` converges absolutely on a neighbourhood of
  `ω = 0`.

The value of the continuation of `I_Q` is transferred to the Levi integral by the signed
factorization of `I_Q` through the Levi integral, in the converse direction proved by
`hasRegularizedLeviTruncatedInnerProduct_of_hasRegularizedTruncatedInnerProduct` (module
`Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductConverseFactorization`). Lapid (2011,
§7, p.324) evaluates the signed summands `(−1)^{dim 𝔞_Q^G} I_Q` of `J_1(T, ω)`, for Eisenstein
constant-term pairs and `T ∈ 𝔞_0^G`, by the factor without the sign; the Library derives the
signed factor `coneFactor`, with exponent `ex_ω(T − T_G)` for arbitrary `T ∈ 𝔞_0`. That theorem
needs a Haar measure on `M_Q(𝔸)` compatible with the Iwasawa decomposition and a weight of
integral `1`. The main theorem allows any Haar measure and any continuous compactly supported
weight, and reduces to that case by linearity.

## Declarations

- `ArthurTruncation.leviTwistedPairingIntegrand_weight_add`: the integrand of the Levi integral
  for the weight `β₁ + a β₀` is the integrand for `β₁` plus `a` times the integrand for `β₀`.
- `ArthurTruncation.leviTwistedTruncatedInnerProduct_smul_weight_add`: if the Levi integrals for
  the weights `β₁` and `β₀` and the measure `μ_M` converge absolutely at `ω`, then the Levi
  integral for the weight `β₁ + a β₀` and the measure `r μ_M` (`r ≥ 0`) at `ω` is
  `r (Levi(β₁) + a Levi(β₀))`. The quotient measure on `(R ∩ M_Q)(F) \ M_Q(𝔸)` of `r μ_M` is `r`
  times that of `μ_M` (`LeftCosetSpace.quotientMeasure_smul`), and the integrals over
  `K × (R ∩ M_Q)(F) \ M_Q(𝔸)` are linear in the integrand.
- `ArthurTruncation.exists_normOneCentreCoordinates`: there are a basis `c_1, …, c_m` of
  `𝔞_G` (`relativeCentralDirections`), a Haar measure `μ₁` on `G(𝔸)^1` and a map
  `s : ℝ^m → G(𝔸)` with `H_G(s(y)) = ∑_r y_r c_r` such that the Haar measure of `G(𝔸)` is
  `∫_{ℝ^m} ∫_{G(𝔸)^1} f(x s(y)) dμ₁(x) dy`. These are the normalizations of
  `RegularizedTruncatedInnerProductFactorizationStatement`, obtained from
  `wavePacketCentreCoordinates` with a basis of `𝔞_G`.
- `StandardParabolicFamily.exists_constantTerm_sum_polynomialOrbit`: let `K` be a maximal compact
  subgroup with `G(𝔸) = P₀(𝔸) K` and `φ` automorphic on `U_P(𝔸) M_P(F) \ G(𝔸)` for a standard
  parabolic `P` of a standard family. For every standard `S ≤ P` the constant term `φ_S` is a
  finite sum `∑_λ c_λ` in which every `c_λ` has the polynomial orbit of exponent `λ` and degree at
  most one bound `m` (`HasPolynomialOrbit`). The constant term is automorphic
  (`constantTermAutomorphy`) and decomposes by Harish-Chandra's finiteness theorem
  (`exists_exponentDecomposition_of_parabolicHarishChandraFiniteness` with
  `parabolicHarishChandraFiniteness`); the degree bound is the maximum of the finitely many
  degrees, and degrees can be raised (`hasPolynomialOrbit_of_degree_le`).
- `StandardParabolicFamily.exists_constantTerm_polynomialOrbitDecomposition`: the same for all
  `S ≤ P` at once, indexed as the hypotheses of `RegularizedTruncatedInnerProductPolyExpStatement`
  ask: numbers `k_S`, exponents `λ_{S,j}`, functions `f_{S,j}` (`j < k_S`) and one degree bound
  `n` with `φ_S = ∑_j f_{S,j}` and `f_{S,j}` of polynomial orbit `(λ_{S,j}, n)` for all `S ≤ P`.
  There are finitely many standard parabolics, so one degree bound serves all of them.
- `ArthurTruncation.exists_forall_apply_ne`: for finitely many pairs `(v, c)` with `v ≠ 0` in a
  finite-dimensional real vector space `V`, some `ω ∈ Hom_ℝ(V, ℂ)` has `ω(v) ≠ c` for all of them.
  Each map `ω ↦ ω(v)` is a nonzero `ℂ`-linear form (a real linear form `f` with `f(v) ≠ 0` gives
  `ω = f` with `ω(v) ≠ 0`), and the set where finitely many nonconstant affine functions do not
  vanish is open and dense in linear coordinates (`isOpenDenseInCoordinates_affineNonvanishing`).
- `exists_hasRegularizedLeviTruncatedInnerProduct_of_squareIntegrable`: assume
  `RegularizedTruncatedInnerProductPolyExpStatement` and
  `LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement`. Given the data of
  `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (`F`, `G`, `i`, `ν`, `D`, `hρ`, the
  four conditions on `K`, `rho`, `hsmooth`, `hcalc`, `hrho`), there is `c₀ ∈ ℝ` such that for
  every standard index `S` (the parabolic `Q`), Haar measure `μ_M` on `M_Q(𝔸)`, linear
  isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, continuous compactly supported `β : ℝⁿ → ℝ`, forms
  `φ`, `ψ ∈ A^2_Q` and `T` with `c₀ < α(T)` for every simple relative root `α`, there are `ω₁`
  and `v₁` with `HasRegularizedLeviTruncatedInnerProduct … S.1 μ_M T e β ρ_Q ρ_Q φ ψ ω₁ v₁`.

## Proof of the main theorem

Let `𝓕` be the standard family of the maximal split torus
(`StandardParabolicFamily.ofMaximalSplitTorus`). Take the coordinates `c`, `μ₁`, `s` on the
centre from `exists_normOneCentreCoordinates`. The PolyExp statement for `μ₁` gives a threshold
`c₁`, the hyperplane data `H` and its conclusion; the convergence statement gives a threshold
`c₂`. Put `c₀ = max(c₁, c₂)` and fix the data `S`, `μ_M`, `e`, `β`, `φ`, `ψ`, `T`.

1. The first condition of `IsSquareIntegrableInducedForm` is automorphy on
   `U_Q(𝔸) M_Q(F) \ G(𝔸)`. The index `⟨S.roots, _⟩` of `Q` in `𝓕` is `𝓕.finsetIndex S.1`
   (`finsetIndex_val_eq`), and the parabolic data of `𝓕` at this index are the standard ones by
   definition, so `φ` and `ψ` are automorphic on `𝓕.finsetIndex S.1` (`IsAutomorphicOn`).
2. `exists_constantTerm_polynomialOrbitDecomposition` decomposes the constant terms of `φ` and of
   `ψ` along every `S' ≤ Q`. With the bound `b = max(max_S k_S, max_S k'_S)` and the degree
   `max(n₁, n₂)` the PolyExp statement gives its conclusion. `exists_forall_apply_ne` gives
   `ω₀` off the hyperplanes `H`, and the first conjunct of the conclusion gives a value `u` at `ω₀`
   of the continuation of `I_Q` (`HasRegularizedTruncatedInnerProduct` with `Δ_0^P = Δ_0^Q`).
3. `iwasawaCompatibleMeasureExistence` gives a Haar measure `μ'_M` on `M_Q(𝔸)` compatible with
   the Iwasawa decomposition. Haar measures on the locally compact second countable group
   `M_Q(𝔸)` are proportional: `μ_M = r μ'_M` with `r = haarScalarFactor μ_M μ'_M`
   (`isMulLeftInvariant_eq_smul`).
4. Let `β₀` be the normalized bump function of `ContDiffBump` centred at `0` with radii `1` and
   `2`: continuous, compactly supported, of integral `1`. With `a = ∫β − 1` and
   `β₁ = β − a β₀`, `β₁` is continuous, compactly supported, of integral `1`, and
   `β = β₁ + a β₀`.
5. The convergence statement, applied to `(μ'_M, β₁)`, `(μ'_M, β₀)` and `(μ_M, β)`, gives sets
   `W₁`, `W₀`, `W` containing `0`, open in linear coordinates, on which the respective Levi
   integrals converge absolutely.
6. The converse factorization, applied to `μ'_M` and the weights `β₁` and `β₀` with the set `W₁`,
   respectively `W₀`, turns `u` into values `coneFactor(ω₀)⁻¹ u` at `ω₀` of the continuations of
   both Levi integrals. Its hypotheses: `φ`, `ψ` are continuous (part of automorphy), left
   invariant under `U_Q(𝔸) M_Q(F)`, and `A_Q`-equivariant with the exponent `ρ_Q` (the second
   condition of `IsSquareIntegrableInducedForm`).
7. On `W ∩ W₁ ∩ W₀`, a set containing `0` and open in linear coordinates,
   `Levi(μ_M, β) = r Levi(μ'_M, β₁) + r a Levi(μ'_M, β₀)` by
   `leviTwistedTruncatedInnerProduct_smul_weight_add`. The Levi integrals are holomorphic on the
   interiors of their convex regions of convergence
   (`isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct`), so `hasContinuationValue_sum`
   with the coefficients `r`, `r a` gives a value at `ω₀` of the continuation of
   `Levi(μ_M, β)`. `hasRegularizedLeviTruncatedInnerProduct_iff` restates this as
   `HasRegularizedLeviTruncatedInnerProduct` at `ω₁ = ω₀`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`): §5.2 (p.320) for the integral `I(φ, ψ, T, ω)` of square-integrable forms and its
  continuation, Lemma 5 (2) (p.321) for the continuation of `I_P`, §7 (p.324) for the evaluation
  of the signed summands `(−1)^{dim 𝔞_Q^G} I_Q` of `J_1(T, ω)` through the Levi integral, from
  which the Library derives the signed factorization of `I_Q`.

Provenance: derived. Lapid uses the continuation of the integral over `M_Q` without isolating
this step; the reduction to the PolyExp statement, the convergence near `0` and the converse
factorization, and the reduction of an arbitrary Haar measure and weight to normalized ones by
linearity, are internal.

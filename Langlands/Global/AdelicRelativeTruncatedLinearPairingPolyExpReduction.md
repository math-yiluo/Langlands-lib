# Truncated Levi pairings from the terms of Arthur's `Γ'` expansion

Module `Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpReduction`. It imports the
statement modules `Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpStatement`,
`Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpStatement` and
`Langlands.Global.AdelicNestedConstantTermExponentStatement`, the module
`Langlands.Global.ArthurTruncationGammaExpansion` (Arthur's `Γ'` expansion of the relative
truncation operator) and `Langlands.Analysis.PolynomialExponentialArithmetic` (sums and translates
of polynomial exponential functions).

The setting is that of the statement modules: a connected reductive group `G` over a number field
`F` with a maximal split torus `T`, a generic cocharacter `ν`, relative root data `D`, a maximal
compact subgroup `K` of `G(𝔸)` that is an Iwasawa compact for every standard parabolic subgroup,
and the canonical standard parabolic family `𝓕 = StandardParabolicFamily.ofMaximalSplitTorus`. A
standard parabolic subgroup `Q` is recorded by its set `Δ_0^Q = SQ` of simple roots. `Λ^{T,Q}` is
the relative truncation `ArthurTruncation.relativeTruncation`, `φ_R` is the constant term along
`R`, and `𝔞_0 = V T`.

## Role and origin

Lapid (2011, formula (11), printed p. 321) states that truncated inner products of automorphic
forms on a Levi subgroup agree with polynomial exponential functions of the truncation parameter
`T`. The agreement holds for `T` sufficiently regular in the positive chamber, the standing
assumption from §5.1 (printed p. 318) on; it need not hold on all of `𝔞_0`. The
statement `RelativeTruncatedLinearPairingPolyExpStatement` is the linear form of (11), for the Levi
subgroup `M_Q`. For `φ, ψ ∈ 𝒜_Q` whose constant terms along every standard `R ⊆ Q` are given sums
of generalized eigenfunctions of `A_R`, it gives a polynomial exponential function `P` such that

  `∫_{M_Q(F) \ M_Q(𝔸)¹} Λ^{T,Q} φ(m g) · conj(ψ(m g)) dm = P(T)`

for every `T` with `c₀ < α(T)` for all simple roots `α`, where `c₀` is a threshold. The
exponents of `P` are the forms
`relativeTruncatedInnerProductExponent SQ R λ λ'`, `T ↦ ⟨λ + λ̄' − 2ρ_R, (T^Q)_R⟩`, for exponents
`λ`, `λ'` of the given decompositions of `φ_R`, `ψ_R`. Only `φ` is truncated. `Λ^{T,Q}` is
Arthur's relative truncation, in which the `R`-term carries the sign `(−1)^{dim 𝔞_R^Q}`. Lapid's
printed operator (p. 312) uses `(−1)^{dim 𝔞_R^G}` instead. The two differ by the constant factor
`(−1)^{dim 𝔞_Q^G}`, which does not affect whether the pairing is polynomial exponential, nor its
exponents.

For (11), Lapid refers to Lapid–Rogawski (2003, Proposition 8.4.1). The proof followed here
writes the truncation operator at `T_1 + X` through the operators `Λ^{T_1,R}` and the functions
`Γ'_R(·, X)`, as Arthur does (1981, §2, pp. 13–16). This module carries out the bookkeeping
that turns this expansion into the linear form of (11). The theorem
`relativeTruncatedLinearPairingPolyExp_of_gammaTerm` proves the implication

  `RelativeTruncationGammaTermPolyExpStatement` ∧ `NestedConstantTermExponentStatement` ∧
  `NestedExponentPairingStatement` → `RelativeTruncatedLinearPairingPolyExpStatement`.

The three premises are, in words:

- `RelativeTruncationGammaTermPolyExpStatement`: for `R ⊆ Q` and `T_1` beyond a threshold, the
  Levi pairing of the `R`-term `∑_{δ ∈ R(F) \ Q(F)} Λ^{T_1,R} φ(δ ·) Γ'^Q_R(H_0(δ ·) − T_1, X)`
  with `ψ` is integrable and is a polynomial exponential function of `X`. It uses only the
  decompositions of `φ_R` and `ψ_R`. Its exponents are the forms
  `relativeGammaTermExponent SQ SR' R κ κ'`, `X ↦ ⟨κ + κ̄' − 2ρ_R, ((X^Q)_{R'})_R⟩`, for
  `R ⊆ R' ⊆ Q` and exponents `κ`, `κ'` of these decompositions.
- `NestedConstantTermExponentStatement`: in a decomposition of `φ_R` into generalized
  eigenfunctions of `A_R` with distinct exponents, the restriction to `A_{R'}` of the exponent of
  every nonzero summand is an exponent of any given decomposition of `φ_{R'}`.
- `NestedExponentPairingStatement`: `⟨z, (Y_{R'})_R⟩ = ⟨z|_{A_{R'}}, Y_{R'}⟩` for every complex
  parameter `z` of `R`, and restriction to `A_{R'}` commutes with complex conjugation.

The module states and proves only this implication. It does not prove any of the three
premises.

## Results

- `labelFiberSum lab f x`, `labelSupport lab f`, `labelEnum lab f` (regrouping a finite sum by
  labels): for a family `f : Iₓ → M` over a finite type and labels `lab : Iₓ → κ`,
  `labelFiberSum lab f x` is the sum of the `f j` with `lab j = x`. `labelSupport lab f` is the
  finite set of labels whose fibre sum is nonzero, and `labelEnum lab f` enumerates it by
  `Fin (labelSupport lab f).card`. Proved facts: `labelSupport_card_le` (at most `|Iₓ|` labels),
  `labelFiberSum_ne_zero` and `labelEnum_mem` (the fibre sums over the support are nonzero),
  and `sum_eq_sum_labelSupport`, `sum_eq_sum_labelEnum`
  (`∑_j f j = ∑_{x ∈ labelSupport} labelFiberSum x = ∑_t labelFiberSum (labelEnum t)`).
- `StandardParabolicFamily.HasPolynomialOrbit.finset_sum`: a finite sum of functions with
  polynomial orbits along `A_R` (Library predicate `HasPolynomialOrbit`) of the same exponent `λ`
  and degree bound `k` has a polynomial orbit of exponent `λ` and degree bound `k`.
- `StandardParabolicFamily.finsetIndex_le_finsetIndex`: `S ⊆ S'` implies
  `finsetIndex S ≤ finsetIndex S'`.
- `relativeGammaTermExponent_eq_relativeTruncatedInnerProductExponent` (assuming
  `NestedExponentPairingStatement`): for standard indices `S ≤ S'` (parabolic subgroups
  `R ⊆ R'`) and parameters `x`, `y` of `R`,
  `relativeGammaTermExponent J J' S x y = relativeTruncatedInnerProductExponent J S' x' y'`, where
  `J' = Δ_0^{R'}` and `x'`, `y'` are the restrictions of `x`, `y` to `A_{R'}`
  (`nestedExponentRestrict`). In formulas,
  `⟨x + ȳ − 2ρ_R, ((X^Q)_{R'})_R⟩ = ⟨x' + ȳ' − 2ρ_{R'}, (X^Q)_{R'}⟩`.
- `ArthurTruncation.integrable_and_integral_relativeTruncation_mul_eq_sum` (integrating the `Γ'`
  expansion): let `φ` be left invariant under `Q(F)`, `Ω` a measure space, `x : Ω → G(𝔸)`,
  `w : Ω → ℂ` and `T_1 ∈ 𝔞_0`. Suppose that for every `R ⊆ Q` and `X ∈ 𝔞_0` the function
  `q ↦ (∑_{δ ∈ R(F)\Q(F)} Λ^{T_1,R} φ(δ x_q) Γ'^Q_R(H_0(δ x_q) − T_1, X)) w(q)` is integrable
  with integral `P_R(X)`. Then for every `T ∈ 𝔞_0` the function `q ↦ Λ^{T,Q} φ(x_q) w(q)` is
  integrable with integral `∑_{R ⊆ Q} P_R(T − T_1)`.
- `relativeTruncatedLinearPairingPolyExp_of_gammaTerm`: the implication above. It keeps the
  threshold `c₀` of the `Γ'`-term statement. For bounds `b` (number of summands) and `n`
  (degrees), the degree budget is `2^{|Δ_0|} l`, where `l` is the budget that the `Γ'`-term
  statement gives for `b` and `n`.

## Proofs

**Regrouping.** `sum_eq_sum_labelSupport` is `Finset.sum_fiberwise_of_maps_to` over the image of
the labels, followed by dropping the zero fibre sums (`Finset.sum_filter_ne_zero`).
`sum_eq_sum_labelEnum` then re-indexes by the enumeration (`Equiv.sum_comp`).

**Sums of polynomial orbits.** For each `g` choose the polynomials `p_j` of the summands. The
unnormalized action `φ ↦ φ(a ·)` (`StandardParabolicFamily.unnormalizedAction`) is evaluation at
translated points, hence additive in the function. So the orbit of the sum, multiplied by `x^{−λ}`,
is `∑_j p_j(log x)`, and `∑_j p_j` is a polynomial function of degree at most `k`.

**Exponent comparison.** Apply `NestedExponentPairingStatement` to `z = x + ȳ − 2ρ_R` and evaluate
at `Y = X − X_Q`. This identifies `relativeGammaTermExponent` with the pairing of the restriction
`z|_{A_{R'}}` with `(X^Q)_{R'}`. Restriction is linear, commutes with conjugation (second part of
the pairing statement), and maps `ρ_R` to `ρ_{R'}` (the Library's
`StandardParabolicFamily.nestedExponentRestrict_halfModulusParameter`). Hence
`z|_{A_{R'}} = x' + ȳ' − 2ρ_{R'}`.

**Integrating the expansion.** By `ArthurTruncation.relativeTruncation_add_eq_sum_gammaPrime`
with `X = T − T_1`, for every point `y`

  `Λ^{T,Q} φ(y) = ∑_{R ⊆ Q} ∑_{δ ∈ R(F)\Q(F)} Λ^{T_1,R} φ(δy) Γ'^Q_R(H_0(δy) − T_1, T − T_1)`.

Multiply by `w(q)` at `y = x_q`, distribute over the finite sum over `R`, and use that finite sums
of integrable functions are integrable, with integral the sum of the integrals.

**The implication.** Let `c₀` be the threshold of the `Γ'`-term statement. Given `b`, `n`, let `l`
be its degree budget; the budget claimed is `2^{|Δ_0|} l`. Fix `Q`, `μ_M`, `φ`, `ψ`, the
decompositions `φ_S = ∑_j f_{S,j}`, `ψ_S = ∑_j f'_{S,j}` (exponents `λ_{S,j}`, `λ'_{S,j}`) and `g`.
If no `T_1 ∈ 𝔞_0` satisfies `c₀ < α(T_1)` for all simple roots `α`, the conclusion is vacuous
and `P = 0` works. Otherwise fix such a `T_1`.

1. *Regrouped decompositions.* For each `R ⊆ Q`, group the summands of `φ_R = ∑_j f_{R,j}` by
   their exponents and keep only the nonzero fibre sums. The result is a decomposition
   `φ_R = ∑_{κ} c_κ` with distinct exponents `κ`, nonzero summands and at most `b` terms. Each
   `c_κ` has a polynomial orbit of exponent `κ` and degree bound `n`
   (`HasPolynomialOrbit.finset_sum`). The same is done for `ψ_R`.
2. *The terms.* For each `R ⊆ Q`, the `Γ'`-term statement, applied to the regrouped
   decompositions and to `T_1`, gives `P_R ∈ PE_{≤ l}(A_R)` such that the pairing of the `R`-term
   with `ψ` is integrable with integral `P_R(X)` for every `X`. Here `A_R` is the set of the
   forms `relativeGammaTermExponent SQ SR' R κ κ'` with `R ⊆ R' ⊆ Q` and `κ`, `κ'` regrouped
   exponents. These choices of `P_R` are made simultaneously for all `R ⊆ Q`.
3. *The function.* Put `P(T) = ∑_{R ⊆ Q} P_R(T − T_1)`. Each `T ↦ P_R(T − T_1)` lies in
   `PE_{≤ l}(A_R)` (`IsPolyExpWithin.comp_add_const`). The sum has `2^{|Δ_0^Q|} ≤ 2^{|Δ_0|}`
   terms, so `IsPolyExpWithin.finset_sum` and `IsPolyExpWithin.mono_bound` give the budget
   `2^{|Δ_0|} l`.
4. *The exponents.* `IsPolyExpWithin.mono_exponents` reduces the claim to: every element of `A_R`
   is a required exponent. Let `κ`, `κ'` be regrouped exponents of `φ_R`, `ψ_R` and
   `R ⊆ R' ⊆ Q`. The regrouped decomposition of `φ_R` has distinct exponents and nonzero
   summands, so `NestedConstantTermExponentStatement` (with the given decomposition of `φ_{R'}`)
   gives `j` with `κ|_{A_{R'}} = λ_{R',j}`. Likewise there is `j'` with
   `κ'|_{A_{R'}} = λ'_{R',j'}`. By the exponent comparison (with `J' = Δ_0^{R'}`, a set of simple
   roots), `relativeGammaTermExponent SQ SR' R κ κ'` equals
   `relativeTruncatedInnerProductExponent SQ R' λ_{R',j} λ'_{R',j'}`, one of the required
   exponents for `R'`.
5. *The identity.* `φ ∈ 𝒜_Q` is left invariant under `Q(F)`: `Q(F)` lies in the subgroup under
   which automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` are left invariant
   (`rationalImage_le_parabolicQuotientSubgroup`). Apply
   `integrable_and_integral_relativeTruncation_mul_eq_sum` with `Ω = M_Q(F) \ M_Q(𝔸)¹`, its
   quotient measure, `x_q` = (a representative of `q`) · `g` and `w(q) = conj(ψ(x_q))`. For every
   `T`, the pairing is integrable with integral `∑_{R ⊆ Q} P_R(T − T_1) = P(T)`.

The regrouping in step 1 is needed because `NestedConstantTermExponentStatement` applies only to
decompositions with distinct exponents and nonzero summands, while the decompositions in
`RelativeTruncatedLinearPairingPolyExpStatement` are arbitrary. The final theorem is elaborated
with a raised heartbeat limit (`set_option maxHeartbeats 2000000`).

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
  Certain L-Functions, Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9 in the
  volume): the truncation operators of §2, printed p. 312; the class `PE_{≤ l}(A)` of §4, printed
  p. 316; the standing assumption that `T` is sufficiently regular in the positive chamber, §5.1,
  printed p. 318; formula (11), printed p. 321.
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, registered
  as `arthur-1981-trace-formula-invariant-form`, §2, pp. 13–16: the functions `Γ'_R(H, X)` and the
  expansion of the truncation operator at `T + X` through the operators `Λ^{T,R}`. These are used
  here in the relative form for standard parabolic subgroups `R ⊆ Q` of the module
  `Langlands.Global.ArthurTruncationGammaExpansion`.

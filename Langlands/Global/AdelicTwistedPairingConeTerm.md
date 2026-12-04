# The `Q`-term of Lapid's twisted integral as a cone integral

Module `Langlands.Global.AdelicTwistedPairingConeTerm`, namespace
`Langlands.Global.ArthurTruncation`.

Let `Q ⊆ P` be standard parabolic subgroups (`Δ_0^Q = SQ ⊆ SP = Δ_0^P ⊆ Δ_0`) of the canonical
standard parabolic family. The module evaluates the `Q`-term of Lapid's `ω`-twisted integral
`I_P(ϕ, ψ, τ̂_P, T, ω)` (Lapid 2011, §5.2, p.320) in closed form when the relative truncations of
`ϕ`, `ψ` have pure exponents along the split component `A_Q`. This is the computation behind the
hyperplane singularities in `ω` and the polynomial exponential dependence on `T` asserted in
Lapid's Lemma 5 (2) (p.321); Lapid gives no details, and the statements are derived from the
modules named below.

## Definitions

The cone coordinates are `x ∈ ℝ^{Δ_0 ∖ SQ}`, with `v(x) = ∑_α x_α (α^∨)_Q`
(`splitCoordinateVector`) and `b(x)` the corresponding split point.

* `twistedPairingConeExponent SQ ω Λ`: the real-linear form `x ↦ ω(v(x)) + ⟨Λ, log b(x)⟩` on the cone
  coordinates, for `ω ∈ 𝔞_{0,ℂ}^*` and a complex parameter `Λ` of `Q` (`twistedPairingConeExponent_apply`).
* `coneEdge SQ hSQ SP j`: the vector `coneEquiv (coneRootSet SQ Δ_0 SP) e_j` of the cone
  `{y | α(v(y)) > 0 for α ∈ SP ∖ SQ, y_α > 0 for α ∉ SP}` of the `Q`-term. Since `coneEquiv` maps
  the open negative orthant onto the cone, `u_j = coneEdge j` is the negative of the `j`-th
  generating ray `−u_j` of the cone.

## Results

* `exists_isOpen_splitCutoff_ne_zero`: the cut-off `splitCutoff SQ SP T` is nonzero on a nonempty
  open set of coroot coordinates: the preimage of the translated cone, which is open and nonempty
  (`isOpen_region`, `region_nonempty`, `splitCutoff_coneIndex`).
* `exists_twistedPairing_coneTerm`. There is `c > 0`, depending only on `Q`, such that the
  following holds for every `P ⊇ Q`, every `n` and all closed-form data `(node_r, Q_r, R_r)` of
  degree `2n` for the cone of the `Q`-term with Lebesgue measure
  (`Langlands.Analysis.ConeIntegral.IsTranslatedConeData`). Let `ϕ`, `ψ` be continuous functions
  on `U_Q(𝔸) M_Q(F) \ G(𝔸)` with `Λ^{T,Q}ϕ(a y) = a^κ p_y(log a)` and
  `Λ^{T,Q}ψ(a y) = a^{κ'} q_y(log a)` for `a ∈ A_Q`, with polynomials of degree at most `n`. Put
  `λ = twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q)` and suppose that `Re λ(u_j) > 0` for all
  `j`, that is, `Re λ` is negative on every generating ray `−u_j` of the cone (the convergence
  condition of Lapid 2011, §4, Lemma 2, p.316), and that the integrand of the `Q`-term is
  integrable on `Q(F) \ G(𝔸)¹` for
  the quotient of the Haar measure. Then for every `x` the function
  `(m, k) ↦ Λ^{T,Q}ϕ(b(x) m k) conj(Λ^{T,Q}ψ(b(x) m k))` (`splitPairing`) is integrable on
  `M_Q(𝔸)¹ × K`, and

  `∫_{Q(F) \ G(𝔸)¹} integrand = c · C · e^{λ(t(T))} ∑_r e^{−⟨κ + conj κ', log b(node_r)⟩} J_r · Q_r(t(T)) · RegInt(λ(u_·), R_r)`,

  where `t(T) = (ϖ_α(T))_α` (`weightCoordinates`), `J_r` is the integral of `splitPairing` at
  `x = node_r`, `C` is the Jacobian constant `changeConst` of the cone and `RegInt` is
  `negativeOrthantRegularizedIntegral`.

  Proof. `exists_twistedPairingIntegrand_splitIntegral` (module
  `Langlands.Global.AdelicTwistedPairingShellIntegral`) writes the `Q`-term as
  `c ∫ δ(x) e^{⟨ω, v(x)⟩} cutoff(x) I(x) dx` over the coroot coordinates, with
  `I(x) = ∫ splitPairing … x = e^{⟨κ + conj κ', log b(x)⟩} P̄(x)` for a polynomial `P̄` of degree at
  most `2n`. In the cone coordinates (`coneIndexLinearEquiv`, which preserves Lebesgue measure)
  the density is `e^{⟨−2ρ_Q, log b(x)⟩}` (`relativeSplitCoordinateDensity_toReal_eq_cexp`), the
  vector `v(x)` is `splitCoordinateVector` (`relativeSplitVector_coneIndex`) and the cut-off is
  the indicator of the translate by `t(T)` of the cone (`splitCutoff_coneIndex`). So the
  integrand is `1_{t(T) + R₀} e^{λ} p` with `p = P̄` in cone coordinates, and the closed-form data
  give the integral in terms of the values `p(node_r) = e^{−⟨κ + conj κ', log b(node_r)⟩} J_r`.

## Dependence on `ω`

* `twistedPairingConeExponent_eq_evalAt_add`: `twistedPairingConeExponent ω Λ x = ω(v(x)) + twistedPairingConeExponent 0 Λ x`, so the
  exponent is an affine function of `ω`; `evalAt` is evaluation at a vector as a complex-linear
  form on `𝔞_{0,ℂ}^*` (module `Langlands.Analysis.Meromorphic.AffineDenominators`).
* `coneRegularSet SQ hSQ SP Λ`: the set of `ω` with `twistedPairingConeExponent ω Λ (u_j) ≠ 0` for every
  `j`. By `coneRegularSet_eq` it is the complement of the affine hyperplanes
  `ω(v(u_j)) = −twistedPairingConeExponent 0 Λ (u_j)`.
* `splitCoordinateVector_coneEdge_ne_zero`: `v(u_j) ≠ 0`, because `v` and `coneEquiv` are
  injective. Hence `isOpenDenseInCoordinates_coneRegularSet`: the regular set is open and dense in
  linear coordinates.
* `isMeromorphicInCoordinatesOn_coneKernel`: for fixed `x₀`, a constant `a` and a polynomial `R`,
  `ω ↦ a e^{twistedPairingConeExponent ω Λ (x₀)} RegInt(twistedPairingConeExponent ω Λ (u_·), R)` is meromorphic in linear
  coordinates with domain of holomorphy `coneRegularSet`
  (`isMeromorphicInCoordinatesOn_cexp_mul_negativeOrthantRegularizedIntegral`). The closed form of
  `exists_twistedPairing_coneTerm` is a finite sum of such functions.
* `re_twistedPairingConeExponent_coneEdge_pos`: if `C ≥ ∑_α |Re twistedPairingConeExponent 0 Λ (e_α)|` and
  `Re ω(β^∨) < −C` for all simple roots `β` (`negativeCorootParameters`), then
  `Re twistedPairingConeExponent ω Λ (u_j) > 0` for all `j`, so the real part of the exponent is
  negative on every generating ray `−u_j` of the cone. Indeed `v(e_α) = (α^∨)_Q`
  (`splitCoordinateVector_bvec`) and `Re ω((α^∨)_Q) ≤ Re ω(α^∨) < −C`
  (`re_apply_levelProjection_realCoroot_le`), so `Re twistedPairingConeExponent ω Λ (e_α) < 0`.
  The generating ray `−u_j` has nonnegative coordinates and a positive `j`-th coordinate, so
  `re_apply_coneEquiv_pos` gives `Re twistedPairingConeExponent ω Λ (−u_j) < 0`.

## The closed form as a function of `ω` and `T`

* `pairTermValue SQ hSQ SP node Q R cQ κ κ' ϕ ψ ω T`: the right side of
  `exists_twistedPairing_coneTerm` with the constant `cQ` in place of `c`, defined for all `ω` and
  `T` (the integrals `J_r(T)` are Bochner integrals, zero when not convergent).
* `isMeromorphicInCoordinatesOn_pairTermValue`: for fixed `T`, `ω ↦ pairTermValue … ω T` is
  meromorphic in linear coordinates with domain of holomorphy
  `coneRegularSet SP (κ + conj κ' − 2ρ_Q)`: it is a finite sum over `r` of the functions of
  `isMeromorphicInCoordinatesOn_coneKernel` (`isMeromorphicInCoordinatesOn_sum'`).
* `exists_isPolyExpWithin_pairTermValue`: let the functions `Q_r` be polynomial of degree at most
  `2n`, and suppose that on a set `C₀ ⊆ 𝔞_0` every `J_r(T)` agrees with a function in
  `PE_{≤ l}(A)` (`Langlands.Analysis.IsPolyExpWithin`). Then for every `ω` there is
  `p ∈ PE_{≤ |ρ| l (2n+1)}(λ_ω ∘ t + A)` with `pairTermValue … ω T = p(T)` for `T ∈ C₀`, where
  `λ_ω = twistedPairingConeExponent ω (κ + conj κ' − 2ρ_Q)` and `t = weightCoordinates`. Each summand is a
  constant times `e^{λ_ω(t(T))} Q_r(t(T)) q_r(T)`
  (`IsPolyExpWithin.exp_mul_polynomial_mul`, `IsPolyExpWithin.const_mul`,
  `IsPolyExpWithin.finset_sum`).

* `coneTermConstant SQ hSQ`, `coneTermConstant_pos`, `twistedPairing_coneTerm_spec`: a chosen
  constant `c > 0` of `exists_twistedPairing_coneTerm` (it depends only on `Q`) and the statement
  of that theorem for this constant. With it, the right side of the closed form is
  `pairTermValue … (coneTermConstant SQ hSQ) …`.

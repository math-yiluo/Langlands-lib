# Values of the Levi integral from values of `I_Q`

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductConverseFactorization`.

## Mathematical content

Lapid (2011, §7, p.324) evaluates the signed summands `(−1)^{dim 𝔞_Q^G} I_Q(·, ·, τ̂_Q, T, ω)` of
`J_1(T, ω)`, for pairs of constant-term contributions of Eisenstein series and `T ∈ 𝔞_0^G`
(p.318), as an explicit factor without the sign times the Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`. For the regularized integral `I_Q(φ, ψ, τ̂_Q, T, ω)` itself,
of two forms `φ`, `ψ ∈ 𝒜_Q` on which the split centre `A_Q` of `M_Q(𝔸)` acts by `a ↦ a^x` and
`a ↦ a^{x'}`, and for an arbitrary truncation parameter `T ∈ 𝔞_0`, the Library derives the signed
factor

`coneFactor(ω) = vol · (−1)^{|Δ_0 ∖ Δ_0^Q|} e^{ex_ω(T − T_G)} / ∏_{α ∈ Δ_0 ∖ Δ_0^Q} ex_ω(α^∨)`

(module `Langlands.Global.AdelicSplitComponentConeWeight`), with
`ex_ω(H) = ⟨x + x̄' − 2ρ_Q, H_Q⟩ + ω(H_Q)` (`coneExponent`), `T_G` the projection of `T` to `𝔞_G`
and `vol` the volume of the parallelepiped of `corootCovolume`. The minus signs come from the
convergent half-line integrals, and for `T ∈ 𝔞_0^G` the exponent is Lapid's
`⟨x + x̄' − 2ρ_Q + ω, T_Q⟩`. The module
`Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationProof` uses this to obtain
values of the continuation of `I_Q` from values of the continuation of the Levi integral. This
module proves the converse.

## Declarations

- `differentiable_coneExponent_comp`: `ω ↦ ex_ω(H)` is affine, so it is differentiable in linear
  coordinates.
- `isMeromorphicInCoordinatesOn_inv_coneFactor`: `ω ↦ (coneFactor ω)⁻¹` is meromorphic in linear
  coordinates with domain of holomorphy the whole space. In a field `(a · (b / p))⁻¹ = a⁻¹ · p / b`
  holds for all `a`, `b`, `p`, also when one of them is `0`. So
  `(coneFactor ω)⁻¹ = vol⁻¹ · ∏_α ex_ω(α^∨) / ((−1)^{|Δ_0 ∖ Δ_0^Q|} e^{ex_ω(T − T_G)})` at every `ω`, a
  holomorphic function of `ω`. Where some `ex_ω(α^∨)` vanishes, Lean's `coneFactor ω` is `0` by the
  convention `0⁻¹ = 0`, and so is the entire function.
- `hasRegularizedLeviTruncatedInnerProduct_of_hasRegularizedTruncatedInnerProduct`: take the
  objects and normalizations of `RegularizedTruncatedInnerProductFactorizationStatement`: `φ`, `ψ`
  continuous and left invariant under `U_Q(𝔸) M_Q(F)`, the `A_Q`-equivariance with exponents `x`,
  `x'`, a basis `c` of `𝔞_G`, a Haar measure `μ₁` on `G(𝔸)¹` with the section `s`, a Haar measure
  `μ_M` on `M_Q(𝔸)` compatible with the Iwasawa decomposition, and a measurable weight `β` of
  integral `1`. Suppose that the Levi integral converges absolutely on a nonempty set `W` open in
  linear coordinates. If `u` is a value at `ω₀` of the meromorphic continuation of `I_Q`
  (`HasRegularizedTruncatedInnerProduct` with `Δ_0^P = Δ_0^Q`), then `coneFactor(ω₀)⁻¹ · u` is a
  value at `ω₀` of the meromorphic continuation of the Levi integral
  (`HasRegularizedLeviTruncatedInnerProduct`). There is no condition on `ω₀`.

## Proof

Take `ω₁ ∈ W`. By `exists_shift_coneExponent_re_neg` there is a linear form `ξ` that factors
through the projection to `𝔞_Q`, with `Re ex_{ω₁+ξ}(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q`. Let `Z` be
the half space of the `ω` with `Re ex_ω(α^∨) < 0` for all these `α`, and put
`W' = (W + ξ) ∩ Z`. This set is open in linear coordinates (`isOpen_preimage_setOf_coneExponent_re_neg`)
and contains `ω₁ + ξ`. For `ω ∈ W'`:

- the Levi integral converges at `ω`, because it converges at `ω − ξ ∈ W` and its region of
  convergence is invariant under `ξ` (`isLeviTwistedTruncatedInnerProductConvergent_add`);
- hence `I_Q` converges at `ω` and `I_Q(ω) = coneFactor(ω) · Levi(ω)`
  (`twistedTruncatedInnerProduct_eq_coneFactor_mul`);
- `coneFactor(ω) ≠ 0` (`coneFactor_ne_zero`: no `ex_ω(α^∨)` vanishes on `Z`), so
  `Levi(ω) = coneFactor(ω)⁻¹ · I_Q(ω)`.

`I_Q` is holomorphic on the interior of its convex region of convergence
(`isConvexHolomorphicOn_twistedTruncatedInnerProduct`). `HasContinuationValue.mul_factor`, with
the roles of the two integrals exchanged (`J_L = I_Q`, `J_G` the Levi integral, factor
`coneFactor⁻¹`), turns the value `u` of the continuation of `I_Q` at `ω₀` into the value
`coneFactor(ω₀)⁻¹ · u` of the continuation of the Levi integral.

The shift argument of the forward direction, `HasContinuationValue.mul_factor_of_shift`, does not
reverse: the region of convergence of `I_Q` is not invariant under the translations. The
hypothesis that the Levi integral converges on `W` takes its place.

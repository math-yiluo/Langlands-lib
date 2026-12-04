# Factorization of the regularized integral `I_Q` through the Levi integral: proof

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationProof`, namespaces
`Langlands.Analysis.Meromorphic`, `Langlands.Global.ArthurTruncation` and `Langlands.Global`.

## Result

`Langlands.Global.regularizedTruncatedInnerProductFactorization` proves
`RegularizedTruncatedInnerProductFactorizationStatement` (module
`Langlands.Global.AdelicRegularizedTruncatedInnerProductFactorizationStatement`): Lapid, *On
Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §7 (p.324).
For `φ`, `ψ ∈ 𝒜_Q` on which the split centre of `M_Q(𝔸)` acts by `a ↦ a^x`, `a ↦ a^{x'}`, put
`Λ = x + x̄' − 2ρ_Q` and `ex(H) = ⟨Λ, H_Q⟩ + ω₀(H_Q)`, and suppose `ex(α^∨) ≠ 0` for all
`α ∈ Δ_0 ∖ Δ_0^Q`. If `v` is a value at `ω₀` of the meromorphic continuation of the weighted
full-Levi integral `leviTwistedTruncatedInnerProduct`, then

`(−1)^{|Δ_0 ∖ Δ_0^Q|} vol(𝔞_Q^G / L_Q) e^{ex(T − T_G)} ∏_α ex(α^∨)⁻¹ · v`

is a value at `ω₀` of the meromorphic continuation of `ω ↦ I_Q(φ, ψ, τ̂_Q, T, ω)`.

Lapid (§7, p.324) evaluates the signed summands `(−1)^{dim 𝔞_Q^G} I_Q` of `J_1(T, ω)`, for
pairs of constant-term contributions of Eisenstein series, by the factor without the sign, using
the compact average over `K` of the norm-one Levi integral of §5.2 (p.320). For `I_Q` itself the
formula above, sign included, is derived in the Library: the sign comes from the `|Δ_0 ∖ Δ_0^Q|`
convergent half-line integrals `∫_a^∞ e^{zt} dt = −e^{za}/z`, `Re z < 0`
(`integrable_and_integral_indicator_Ioi_cexp`, module
`Langlands.Analysis.ParallelepipedChangeOfVariables`), whose product is computed in
`prod_neg_cexp_coneExponent_div` and enters `integrable_and_integral_coneWeight_eq` (module
`Langlands.Global.AdelicSplitComponentConeWeight`).
The formalized Levi integral is the weighted full-Levi version of the norm-one integral: it
inserts a weight `β` along the split direction. With compatible product measures, the central
exponents cancel the corresponding character power, and the hypothesis `∫ β = 1` of the statement
recovers the source normalization. The proof first establishes the formula where the integrals
converge and extends it by meromorphic continuation off the denominators' hyperplanes.

## Outline

Write `ex_ω = coneExponent … ω` and `fac(ω) = coneFactor … ω`
(module `Langlands.Global.AdelicSplitComponentConeWeight`); the factor in the statement is
`fac(ω₀)`. Let `C_L` be the set of `ω` at which all terms of the Levi integral converge
absolutely (`IsLeviTwistedTruncatedInnerProductConvergent`) and `Z` the set of `ω` with
`Re ex_ω(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q`.

1. For `ω ∈ C_L ∩ Z`, every term of `I_Q` converges absolutely and is `fac(ω)` times the
   corresponding term of the Levi integral
   (`integrable_and_integral_twistedPairingIntegrand_term`), so `I_Q(ω) = fac(ω) · I^{M_Q}(ω)`
   (`twistedTruncatedInnerProduct_eq_coneFactor_mul`).
2. `C_L` is invariant under the translations `ω ↦ ω + ξ` by linear forms `ξ` on `𝔞_0` that
   factor through the projection to `𝔞_Q`
   (`isLeviTwistedTruncatedInnerProductConvergent_add`), and every `ω` has such a translate in
   `Z` (`exists_shift_coneExponent_re_neg`).
3. `Z` is open in linear coordinates (`isOpen_preimage_setOf_coneExponent_re_neg`), `fac` is
   meromorphic in linear coordinates and holomorphic at `ω₀`
   (`isMeromorphicInCoordinatesOn_coneFactor`), and in every linear coordinate system the region
   of convergence `C_L` is convex and the Levi integral is holomorphic on its interior
   (`IsConvexHolomorphicOn`, by `isConvexHolomorphicOn_leviTwistedTruncatedInnerProduct`).

`HasContinuationValue.mul_factor_of_shift` (module
`Langlands.Analysis.Meromorphic.ContinuationFactor`) then gives the value `fac(ω₀) · v`. The
given continuation `I` of the Levi integral, with domain of holomorphy `U`, agrees with it on a
nonempty set `W₀ ⊆ C_L` open in linear coordinates. Choose a translation `ξ` as in step 2 that
moves a point of `W₀` into `Z`; the set `W = (W₀ + ξ) ∩ Z` is a nonempty subset of `C_L ∩ Z` open in linear
coordinates. By the identity theorem on the interior of `C_L`, `I` equals the Levi integral on
`W ∩ U`, so the product `fac · I` agrees with `I_Q` on `W ∩ U`, which is nonempty because `U` is
dense.

## Statements on meromorphy

* `isOpen_preimage_setOf_forall_re_affine_neg`: for finitely many affine functions
  `ω ↦ c_j + L_j(ω)` on a complex vector space, the set where all have negative real part is
  open in every linear coordinate system (linear maps on `ℂ^n` are continuous).
* `isMeromorphicInCoordinatesOn_const_mul_cexp_div_prod`:
  `ω ↦ C · (C' e^{c₀ + L₀(ω)} / ∏_j (c_j + L_j(ω)))` is meromorphic in linear coordinates with
  domain of holomorphy the set where no denominator vanishes, if no denominator is identically
  zero. It is a product of the functions of `isMeromorphicInCoordinatesOn_cexp_affine`,
  `isMeromorphicInCoordinatesOn_inv_affine` and `isMeromorphicInCoordinatesOn_finsetProd`.

In the application `c_v = ⟨Λ, v_Q⟩` and `L_v` is the evaluation `ω ↦ ω(v_Q)` (`evalAt`), so that
`ex_ω(v) = c_v + L_v(ω)`:

* `isMeromorphicInCoordinatesOn_coneFactor`: `ω ↦ coneFactor(ω)` is meromorphic in linear
  coordinates, with domain of holomorphy the set of the `ω` with `ex_ω(α^∨) ≠ 0` for all
  `α ∈ Δ_0 ∖ Δ_0^Q`, if none of the functions `ω ↦ ex_ω(α^∨)` vanishes identically. In the
  theorem they do not vanish at `ω₀`.
* `isOpen_preimage_setOf_coneExponent_re_neg`: the half space `Z` is open in linear
  coordinates.

## Translations of `ω`

* `leviTwistedPairingIntegrand_add_of_comp_levelProjection`: if `ξ(v_Q) = ξ(v)` for all `v`,
  the integrand of the `R`-term of the Levi integral is the same at `ω + ξ` and at `ω`. It
  depends on `ω` through `e^{ω(H_R − H_Q)}` (`leviTwistedPairingIntegrand_eq_mul_cexp`), and
  `(H_R − H_Q)_Q = 0` for `R ⊆ Q` (`levelProjection_nested`).
* `isLeviTwistedTruncatedInnerProductConvergent_add` and
  `leviTwistedTruncatedInnerProduct_add`: consequently the region of convergence `C_L` of the
  Levi integral is invariant under `ω ↦ ω + ξ`, and the Levi integral has the same value at
  `ω + ξ` and at `ω`.
* `coneExponent_add`: `ex_{ω + ξ}(v) = ex_ω(v) + ξ(v_Q)`.
* `exists_shift_coneExponent_re_neg`: for every `ω` there is `ξ` with `ξ(v_Q) = ξ(v)` and
  `Re ex_{ω + ξ}(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q`. Take `ξ = −t ∑_β ϖ_β(·_Q)`, the sum over
  `β ∈ Δ_0 ∖ Δ_0^Q` of the weights for `Δ_0`: `ϖ_β((α^∨)_Q) = ϖ_β(α^∨) = δ_{αβ}`
  (`ArthurRelative.weight_levelProjection_of_not_mem`, `ArthurRelative.weight_coroot`), so
  `ex_{ω + ξ}(α^∨) = ex_ω(α^∨) − t`, and `t = 1 + ∑_α |Re ex_ω(α^∨)|` suffices.

## The terms

* `exists_centralSplitData`: for a basis `c` of `𝔞_G` there are a split component of `G` that
  factors through the maximal split torus, with a trivialization, and a basis `b` of `𝔞_G`
  with `b_r = c_r`, such that the restriction of rational characters to it is injective with
  image of finite index. The split component is that of the top parabolic subgroup of the
  canonical standard parabolic family
  (`StandardParabolicFamily.isSplitComponent_topSplitComponent`); the last property is the
  Library theorem `characterRestriction`.
* `integrable_and_integral_twistedPairingIntegrand_term`: for `R ⊆ Q`, with the objects and
  normalizations of the statement, if `Re ex_ω(α^∨) < 0` for all `α ∈ Δ_0 ∖ Δ_0^Q` and the
  integrand of the `R`-term of the Levi integral is integrable on
  `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`, then the integrand of the `R`-term of `I_Q` is integrable on
  `R(F) \ G(𝔸)¹` and its integral is `fac(ω)` times the iterated integral over `K` and
  `(R ∩ M_Q)(F) \ M_Q(𝔸)` of the Levi integrand. This is
  `integrable_and_integral_twistedPairingIntegrand_of_eq` (module
  `Langlands.Global.AdelicTwistedPairingLeviFactorization`) for the set `J = SQ`, with the
  split component of `exists_centralSplitData`; the integral over the product is the iterated
  integral by Fubini's theorem.

* `twistedTruncatedInnerProduct_eq_coneFactor_mul`: for `ω ∈ C_L` with `Re ex_ω(α^∨) < 0` for
  all `α ∈ Δ_0 ∖ Δ_0^Q`, all terms of `I_Q(φ, ψ, τ̂_Q, T, ω)` converge absolutely
  (`IsTwistedTruncatedInnerProductConvergent`) and
  `twistedTruncatedInnerProduct` equals `fac(ω)` times `leviTwistedTruncatedInnerProduct` with
  the weight of integral one. The proof sums the preceding statement over `R ⊆ Q`.

## The theorem

`regularizedTruncatedInnerProductFactorization` applies
`HasContinuationValue.mul_factor_of_shift` to the Levi integral
(`leviTwistedTruncatedInnerProduct`, with `hasRegularizedLeviTruncatedInnerProduct_iff`) and to
`I_Q` (`twistedTruncatedInnerProduct`, with `hasRegularizedTruncatedInnerProduct_iff`). The
identity on `C_L ∩ Z` is `twistedTruncatedInnerProduct_eq_coneFactor_mul`; the continuity of
`φ`, `ψ` and their invariance come from the hypothesis that they are automorphic forms on
`Q(F) U_Q(𝔸) \ G(𝔸)`. The value `fac(ω₀) · v` is the value of the statement after unfolding
`coneFactor` and `corootCovolume`.

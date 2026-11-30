# Height powers along an elementary chain with inverted step roots

Module `Langlands.Global.AdelicIntertwiningInvertedRootHeight`.

Throughout, `fam` is a standard parabolic family of a connected reductive group `G` over a
number field `F`, and `K` is a compact subgroup of `G(𝔸)` with `P_J(𝔸) K = G(𝔸)` for every
standard index `J` (`IsIwasawaCompact (fam.p J) K`, which requires both the compactness of `K`
and the product condition). For `x ∈ G(𝔸)` and a parameter
`λ ∈ X^*(P_J) ⊗ ℂ`, the height power is `m_{P_J}(x)^λ = exp ⟨λ, H_{P_J}(x)⟩`
(`IsIwasawaCompact.heightPower`). For a character `β` of the split component `A_I`, the root
form `B(·|_{A_I}, β)` (`ParabolicRootPresentation.realRootFunctional`, and `rootFunctional` on
complex parameters) is the one used in `StandardParabolicFamily.IsInvertedRootRegular`.

The module computes the absolute value of `m_{P_I}(n⁻¹ v)^λ` exactly, for a rational Weyl
representative `n` and `v` in the unipotent radical of the target parabolic. The result is an
exponential of a combination of root forms of roots inverted by `n`, with coefficients bounded
above independently of `λ`.

## Helper results

- `realParameterPairing_rationalCharacterRestrictReal`: restriction of real parameters along a
  morphism `f : H' → H` is adjoint to the covariant map of real character duals.
- `exists_eq_mul_of_forall_eq_zero`: a real linear form that vanishes wherever another one
  vanishes is a scalar multiple of it.
- `AdelicGroupPoints.IsIwasawaCompact.height_eq_realCharacterDualMap_of_comp_eq`:
  `H_P = f_*(H_{P'})` for a morphism `f : P' → P` of parabolics over `G`.

## Main results

**Weyl transport** (`StandardParabolicFamily.exists_heightPower_inv_mul_eq`). Let `(W, C)` be a
Weyl conjugation from `P_S` to `P_Q` (`IsWeylConjugation`) and `π` a retraction of the Levi of
`P_Q`. For every `x ∈ G(𝔸)` there is `u ∈ U_Q(𝔸)` such that, for every parameter `λ` of `P_S`,

`m_{P_S}(W⁻¹ x)^λ = m_{P_Q}(x)^{wλ} · m_{P_S}(W⁻¹ u)^λ`,

where `wλ = weylParameter (fam.l S) C π λ`.

*Proof.* Write `x = p₀ k` with `p₀ ∈ P_Q(𝔸)` and `k ∈ K`, and `p₀ = m₀ u` with `m₀` in the Levi
and `u` in the radical. The Levi decomposition is an isomorphism by
`Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication`. By
`IsWeylConjugation.comp_eq`, `W⁻¹ m₀ W` is the image of `C(m₀)` in `P_S(𝔸)`. Hence
`W⁻¹ x = C(m₀) · (W⁻¹ u) · k`, and the height of `P_S` adds `log C(m₀)` to the height of
`W⁻¹ u`. On the other side `H_{P_Q}(x)` is the character logarithm of `m₀`, since `u` is
unipotent. Then `weylParameter_power` and `l_Q ≫ π = 1` identify `m_{P_Q}(x)^{wλ}` with
`C(m₀)^λ`.

**Elementary step** (`StandardParabolicFamily.exists_norm_heightPower_step_eq`). Let
`S = L ∪ {a}` for a simple root `a ∉ L`, let `L' ⊆ S`, and let `n` be a rational point of the
standard Levi of `S`. There is `C` such that for every `v ∈ U_{L'}(𝔸)` there is `κ ≤ C` with

`‖m_{P_L}(n⁻¹ v)^λ‖ = exp (κ · Re B(λ|_{A_L}, a ∘ f_L))` for every parameter `λ` of `P_L`.

*Proof.* The point `n⁻¹ v` lies in `P_S(𝔸)`, with `n` rational and `v` unipotent, so its
`P_S`-height vanishes. Since `H_{P_S}` is the image of `H_{P_L}` under the inclusion
`P_L → P_S`, the real form `ρ ↦ ⟨ρ, H_{P_L}(n⁻¹ v)⟩` vanishes on every real parameter of `P_L`
restricted from `P_S`. A real parameter of `P_L` whose root form at `a ∘ f_L` vanishes is such a
restriction (`exists_restrictReal_of_realRootFunctional_eq_zero`). So the form is
`κ · B(·, a ∘ f_L)` by `exists_eq_mul_of_forall_eq_zero`. Since the absolute value of
`m_{P_L}(x)^λ` is the exponential of the pairing of `Re λ` with `H_{P_L}(x)`, this gives the
displayed identity.

For the bound on `κ`, choose a parameter `λ₁` regular enough for
`exists_norm_heightPower_rational_le_projectiveHeight` (exponent `0`) to bound
`‖m_{P_L}(γ)^{λ₁}‖` by a constant `B` for all rational `γ`. Its root form at `a ∘ f_L` is a
number `ρ₁ > 0`, because `a ∘ f_L` is a root of `A_L` in `U_L`
(`restrict_simple_mem_unipotentRoots`). Write `n⁻¹ v = γ ω` with `γ ∈ G(F)` and `ω` in a fixed
compact image of a fundamental set for `U_{L'}(F) \ U_{L'}(𝔸)`
(`exists_isCompact_rational_mul_mem_range`). The compact right-translation bound
`exists_norm_heightPower_mul_le` gives `exp(κ ρ₁) ≤ E · B`, so `κ ≤ log(E B) / ρ₁`.

**Transport of a simple root form** (`exists_invertedRoot_rootFunctional_weylParameter_eq`).
In the setting of `exists_invertedRoot_weylParameter`, the character `β = χ ∘ f_I` of `A_I`, with
`χ = ([W] u)⁻¹ α`, is a root of `A_I` in `U_I` inverted by `n`. Moreover the root form of
`α ∘ f_K` at `wν` equals the root form of `β` at `ν`, for every parameter `ν` of `P_I`. This
strengthens the kernel inclusion of `exists_invertedRoot_weylParameter` to an equality of forms.

*Proof.* Since `u` stabilizes restrictions to `A_I`, `χ` and `[W]⁻¹ α` have the same
restriction to `A_I`, so their root forms agree (`rootFunctional_eq_of_one_tmul_eq`). This
restriction is nonzero: otherwise `[W]⁻¹ α` would lie in the span of `I`, and `α` in the span of
`K`, because `[W]` maps `I` into `K`. That contradicts `α ∉ K` (`one_tmul_notMem_span`). Thus `β`
is a root of `A_I` in `U_I`; `n · χ` is negative by hypothesis, so `β` is inverted by `n`. The
equality of forms is `rootFunctional_weylParameter`.

**The chain formula** (`StandardParabolicFamily.exists_norm_heightPower_inv_eq_exp_sum`). Let
`(n, c)` be an element of `W(P_I, P_{I'})` given by a rational point `n` normalizing the maximal
split torus. There are finitely many roots `β s ∈ invertedRoots I n` and bounds `C s` such that
for every `v ∈ U_{I'}(𝔸)` there are coefficients `κ s ≤ C s` with

`‖m_{P_I}(n⁻¹ v)^λ‖ = exp (∑ s, κ s · B(Re λ|_{A_I}, β s))` for every parameter `λ` of `P_I`.

*Proof.* The relative Weyl group is a Coxeter group on the simple reflections
(`relativeWeylCoxeter`). Write `[n] = x u` with `x` right `W_I`-minimal and `u ∈ W_I`
(`exists_right_minimal_decomposition`). Then `x` admits a reduced chain of rank-one steps from
`I` to `I'` (`hasReducedRankOneChain_of_right_minimal`). The `t`-th step is an element `g_t` of
the Weyl group of the Levi of `L_t ∪ {a_t}`, carrying `L_t` to `L_{t+1}`. Lift each `g_t` to a
rational normalizer point `n_t` in that Levi, with Weyl conjugations `c_t`
(`exists_isWeylConjugation_of_image`), and set `W_0 = 1`, `W_{t+1} = n_t W_t`.

By induction on `t`, the formula holds with `W_t` in place of `n` and `U_{L_t}` in place of
`U_{I'}`. For `t = 0` the height power is `1`, since `U_I(𝔸)` has trivial `P_I`-height. In the
inductive step, Weyl transport at `x = n_t⁻¹ v` gives the identity of complex numbers
`m_{P_I}(W_{t+1}⁻¹ v)^λ = m_{P_{L_t}}(n_t⁻¹ v)^{W_t λ} · m_{P_I}(W_t⁻¹ u')^λ` for some
`u' ∈ U_{L_t}(𝔸)`. Taking absolute values (`norm_mul`) gives the same product of absolute values,
and the two factors are evaluated separately. The elementary step gives
`‖m_{P_{L_t}}(n_t⁻¹ v)^{W_t λ}‖ = exp(κ' · Re B(W_t λ, a_t ∘ f))` with `κ' ≤ C'`, where `B` is
the complex root form `rootFunctional`. The length conditions of the reduced chain
(`length_lt_simple_mul_mul_of_reducedSteps`) make `(W_t u)⁻¹ a_t` positive and its image under
`[n]` negative. So the transport of simple root forms rewrites the exponent as `κ'` times the
real root form at `Re λ` of a root `β'` of `A_I` in `U_I` inverted by `n`. The induction
hypothesis evaluates the absolute value of the second factor. Height powers with imaginary
parameters can have nontrivial phase, so the formulas hold only for absolute values.

At the end of the chain, `[W_m] = x = [n u⁻¹]`, so `W_m = n z` with `z` a rational point of the
Levi of `P_I`. Then `n⁻¹ v = z · W_m⁻¹ v`, and left multiplication by a rational Levi point does
not change the height power.

## Sources

The decomposition into rank-one steps follows the proof of Mœglin–Waldspurger, *Spectral
decomposition and Eisenstein series* (1995), II.1.6 (iv), pp. 89–90
(`moeglin-waldspurger-1995-spectral-decomposition`, chapter file
`06.1_pp_78_100_Definitions.pdf`, SHA-256
`948dbfd356c2f068c1dc793a52e4c700334eb5236b740f1c775da535b747111c`, PDF pages 12–13). There `w`
is taken minimal in its right class modulo `W_M` and written as a product of the elementary
elements `w_α` of I.1.7. The roots `w_i⁻¹(α_{i+1})` are positive, and by relation (2) there
the roots that are positive multiples of them form the full set of positive roots inverted by
`w`; the pulled-back roots themselves need not exhaust that set (in split `Sp₄` with Levi simple
root `2e₂`, the single elementary step changing the sign of `e₁` inverts both `α` and `2α`, for
`α` the restriction of `e₁` to the split centre). The Lean chain formula uses only that each
selected step root `β s` lies in `invertedRoots I n`, which is what the domination argument
needs; it makes no claim that the `β s` exhaust `invertedRoots I n`. The Lean results above
replace the factorization of the intertwining integral used there with the exact evaluation of
the absolute value of the height power at `n⁻¹ v` along the same chain. The normalizations of height powers and Weyl parameters are those of
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series* (2024), §2.1–§2.2,
pp. 190–191 (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`, journal PDF SHA-256
`6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`).

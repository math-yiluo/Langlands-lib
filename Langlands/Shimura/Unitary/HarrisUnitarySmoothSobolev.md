# A uniform Sobolev bound on a compact quotient of the norm-one group

`Langlands.Shimura.Unitary.HarrisUnitarySmoothSobolev`. Let `G¹ = HarrisUnitaryGroup n I d` be the
norm-one Harris group with its exponential Lie model `𝔤₀ = HarrisUnitaryLieModel n I d`, let `Δ`
be a subgroup of `G¹` with left quotient `Q = Δ \ G¹` (`LeftQuotient Δ`), and let
`S∞ = harrisUnitarySmoothQuotient n I d Δ` be the smooth functions on `Q`. Let
`π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞` be a Lie action that differentiates right translation along tangent
curves (`IsHarrisUnitarySmoothQuotientDifferential`), and let `L : HarrisUnitaryQuotientL2 n I d Δ`
be a square-integrable realization with embedding `ι = L.smoothEmbedding : S∞ → L²`.

The main result, `exists_norm_le_sum_norm_smoothEmbedding`, says that for discrete `Δ` with compact
`Q` there are finitely many words `w_j` in `𝔤¹` and constants `B_j ≥ 0` such that

`|f(z)| ≤ ∑ⱼ B_j ‖ι(π(w_j) f)‖`  for every `f ∈ S∞` and every `z ∈ Q`,

where `π([X₁, …, X_k]) = π(X₁) ⋯ π(X_k)` (in Lean `((w_j).map π).prod f`). This is a Sobolev
inequality: the sup norm of a smooth function is bounded by the square means of finitely many of
its derivatives.

## Auxiliary facts

- `harrisUnitaryLieModelInclusion_mem_realForm`: for `Y ∈ 𝔤₀`, the vector `HarrisUnitaryLieAlgebra.mk Y`
  of `𝔤¹` lies in the real form `harrisUnitaryRealForm n I d`. The Lie model consists of the
  matrices `Y` with `σ(Y) = -Y` (`mem_harrisUnitaryLieModel_iff`), and the real form of the `X`
  with `X + σ(X) = 0`, for `σ = harrisArchimedeanInvolution n I d`.
- `list_prod_map_apply`: for endomorphisms `D i` of a module, `(l.map D).prod v` is the right fold
  `D i₁ (D i₂ (⋯ (D iₖ v)))` of the list `l = [i₁, …, iₖ]`.

## Continuous functions and right translation

- `harrisUnitarySmoothToContinuous`: the inclusion `S∞ → C(Q, ℂ)` as a `ℂ`-linear map. A smooth
  function is continuous by `continuous_harrisUnitarySmoothQuotient`.
- `harrisUnitaryContinuousRightAction`: right translation `(R(g) v)(z) = v(z g)` on `C(Q, ℂ)`, as a
  monoid homomorphism `G¹ →* (C(Q, ℂ) →L[ℂ] C(Q, ℂ))`. Each `R(g)` is composition with the
  continuous map `rightTranslate Δ g` (`ContinuousMap.compCLM`). Multiplicativity is
  `rightTranslate_one` and `rightTranslate_mul`.
- `continuous_rightTranslate_uncurry`: `(g, z) ↦ z g` is jointly continuous on `G¹ × Q`; it is the
  continuous action of `G¹ᵐᵒᵖ` on the quotient.
- `continuous_harrisUnitaryContinuousRightAction`: for each `v ∈ C(Q, ℂ)` the orbit `g ↦ R(g) v`
  is continuous in the topology of `C(Q, ℂ)`. This is
  `ContinuousMap.continuous_of_continuous_uncurry` applied to the jointly continuous
  `(g, z) ↦ v(z g)`. For compact `Q` this topology is that of the sup norm.
- `hasDerivAt_harrisUnitaryContinuousRightAction`: for compact `Q`, `Y ∈ 𝔤₀`, `f ∈ S∞` and every
  `s`, the curve `t ↦ R(exp(t Y)) f` in `C(Q, ℂ)` has derivative `R(exp(s Y)) (π(Y) f)` at `s`.
  At `s = 0` this is the uniform bound on difference quotients
  `eventually_norm_rightTranslate_sub_le` (module
  `Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential`), applied with the one-parameter
  subgroup `harrisUnitaryRealCurve`, which is `t ↦ harrisUnitaryExp n I d (t • Y)` for this `Y`.
  The sup norm is checked pointwise (`ContinuousMap.norm_le`). For general `s` the module
  `Langlands.Representation.Archimedean.CurveDerivativeParametrix` gives
  `OneParameterParametrix.hasDerivAt_orbit_of_hasDerivAt_zero`, since
  `exp((s + t) Y) = exp(s Y) exp(t Y)` (`IsExpLieAlgebra.expG_add_smul`).

## The Sobolev bound

`exists_norm_le_sum_norm_smoothEmbedding` (for discrete `Δ` and compact `Q`). Proof:

1. **Measures.** `exists_harrisUnitaryQuotientL2_isCompatible` gives `c ≠ 0` such that `L.measure`
   is compatible with the Haar measure `μ = c • haar` on `G¹` and the counting measure on `Δ`.
2. **Densities.** Take a basis `b` of `𝔤₀` and the product of exponentials
   `P(t) = exp(t₀ b₀) ⋯ exp(t_{m-1} b_{m-1})` (`IsExpLieAlgebra.prodExp`). By
   `IsExpLieAlgebra.exists_continuous_density_prodExp` there is `ε > 0` such that every continuous
   kernel `K` on `ℝᵐ` supported in the closed `ε`-ball has a continuous compactly supported
   density `κ` on `G¹` with `∫ κ φ dμ = ∫ K(t) φ(P t) dt` for every continuous `φ`.
3. **Parametrix.** Apply `OneParameterParametrix.exists_sum_integral_curveProd_of_hasDerivAt` to
   the representation `R` on the Banach space `C(Q, ℂ)`, the curves `γᵢ(s) = exp(s bᵢ)`, the
   family `e = harrisUnitarySmoothToContinuous` and the operators `Dᵢ = π(bᵢ)`. Its derivative
   hypothesis is `hasDerivAt_harrisUnitaryContinuousRightAction`. The result is words `word j`
   and continuous kernels `K_j` supported in the closed `ε`-ball with
   `f = ∑ⱼ ∫ K_j(t) R(P t)(π(word j) f) dt` in `C(Q, ℂ)` for every `f ∈ S∞`. Here `curveProd γ`
   is `P`, and the right fold of `π(bᵢ)` along `word j` is `π` of the word of the `bᵢ`
   (`list_prod_map_apply`).
4. **Kernel vectors.** Let `κ_j` be the density of `K_j`. The quotient kernel theorem
   `quotientConvolutionKernel` (module `Langlands.Analysis.Local.QuotientConvolutionKernelProof`)
   gives continuous `v_j : G¹ → L²(Q)` with
   `⟪v_j(x), φ⟫ = ∫ κ_j(a) φ(Δ x a) dμ(a)` for every `φ ∈ L²(Q)`.
   The right-hand side is left `Δ`-invariant in `x`, so `‖v_j(x)‖` descends to a continuous
   function on the compact `Q` (`descend`) and is bounded by a constant `C_j`.
5. **Pointwise identity.** Evaluate the identity of step 3 at `z = Δ x`. Evaluation at a point is
   a continuous linear map on `C(Q, ℂ)` (`ContinuousMap.evalCLM`), so it passes under the integrals
   (`ContinuousLinearMap.integral_comp_comm`). With `u_j = π(word j) f`:
   `f(Δ x) = ∑ⱼ ∫ K_j(t) u_j(Δ x P(t)) dt = ∑ⱼ ∫ κ_j(a) u_j(Δ x a) dμ(a)`.
   The last integral is unchanged when `u_j` is replaced by the `L.measure`-almost-everywhere
   equal class `ι(u_j)` (`harrisUnitaryRightConvolution_congr` and `L.smoothEmbedding_apply`), so
   `f(Δ x) = ∑ⱼ ⟪v_j(x), ι(u_j)⟫`.
6. **Bound.** The triangle inequality and Cauchy–Schwarz give
   `|f(Δ x)| ≤ ∑ⱼ max(C_j, 0) ‖ι(π(word j) f)‖`.

## Literature

A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, 2nd ed., AMS 2000, Theorem III.7.5 (printed p. 72): in its proof, the inclusion
of the smooth vectors of the `L²` space of sections in the smooth sections, step (2), follows from
Sobolev's lemma. Corollary III.7.9 (printed p. 73) specializes the theorem to a compact quotient
`Γ \ G`. The bound of this module is a Sobolev inequality of that kind on `Δ \ G¹`, but its proof
is not a citation of Sobolev's lemma: it uses the one-parameter parametrix of J. Dixmier and
P. Malliavin (*Factorisations de fonctions et de vecteurs indéfiniment différentiables*, Bull. Sci.
Math. (2) 102 (1978), §3) to write the value of `f` at a point as a sum of `L²` pairings of finitely
many derivatives of `f` with continuous kernel vectors.

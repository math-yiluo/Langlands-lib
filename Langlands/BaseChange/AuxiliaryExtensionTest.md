# The auxiliary test on `GL_m(E)` before the Galois sum

Let `E/F` be a cyclic extension of nonarchimedean local fields of degree
`d`, with generator `σ`, an integral `F`-basis `b` of `E`
(`IsIntegralBasis b`) and a uniformizer `ϖ` of `F` whose image `ϖ'` in `E`
is a uniformizer of `E`. Let `ι = restrictionEmbedding b m`, let
`ζ_H ∈ GL_m(O_E)` (`zetaGL ζ hζ`) and let `ζ_G = ι(ζ_H)`, the matrix of
`hb.restrictionIntegral m ζ`. Let `φ = testFun ζ_G … Λ_G` be the auxiliary
test on `GL_{md}(F)` (`Λ_G` on the support `ζ_G Fˣ K_a(F)`, zero elsewhere)
and let `Δ = inductionTransferFactor b κ σ e₀`. This module describes the
function `f₁ = C · Δ · (φ ∘ ι)` on `GL_m(E)` as a coset function on the
inducing group `J_H` of `ζ_H`. It deduces that `f₁` is locally constant and is
a finite linear combination of supercuspidal coefficients. The test on
`GL_m(E)` in `AuxiliaryMatchingInput.auxiliaryTest` is a Galois sum of such
an `f₁`. The construction follows Henniart–Herb, *Automorphic induction for
GL(n)*, Appendix A.1–A.2 (printed pp. 185–186), with the scalar support
window of `Langlands.BaseChange.AuxiliaryGroupTest` and the Galois sum of
`Langlands.BaseChange.AuxiliaryMatchingAssembly` in place of the printed
support and cutoff.

## Statements

* `isLocallyConstant_cosetFun`: in a topological group `G`, for an open
  subgroup `J`, an open subgroup `M'` of `J`, a character `Λ : J → ℂˣ` with
  open kernel and any `f : J ⧸ M' → ℂ`, the function
  `g ↦ Λ(g) f(g M')` on `J`, extended by zero, is locally constant.
* `scalarLevelSub Z ζ ϖ a`: for a subgroup `Z` of `Kˣ`, the subgroup
  `Z K_a` of the inducing group `inducingGroup ζ ϖ a`, with
  `principalCongruence_mem_scalarLevelSub`, `scalar_mem_scalarLevelSub` and
  `isOpen_scalarLevelSub`.
* `transferCosetFun F ϖ' ζ hζ c₀`: the function on the cosets of
  `M'_H = Fˣ K_a(E)` (`scalarLevelSub` of the image of `Fˣ`) in `J_H` that is
  `c₀` at the coset of `ζ_H` and `0` elsewhere.
* `transferTest_eq`: assume
  * `σ` generates `E/F` (`IsCyclicAlgebra σ d`), `a ≥ 1`;
  * the residue of `ζ_G` has a separable characteristic polynomial;
  * `κ` is trivial on the units of `O_F`, `e₀ ≠ 0` and
    `σ(e₀) = (-1)^{m(d-1)} e₀`;
  * `Λ_H(c) = Λ_G(c) κ(c)^{m·m·pairCount d}` for the scalars `c ∈ Fˣ`;
  * `Λ_H(k) = Λ_G(ι k)` for `k ∈ K_a(E)`.

  Then `C · Δ · (φ ∘ ι)` equals `h ↦ Λ_H(h) F(h M'_H)` on `J_H` and `0` off
  `J_H`, where `F = transferCosetFun` with value
  `C Δ(ζ_H) Λ_G(ζ_G) Λ_H(ζ_H)⁻¹`.
* `isLocallyConstant_transferTest`: under the same hypotheses, if `Λ_H` has
  open kernel, `f₁` is locally constant.
* `transferTest_mem_span`: under the same hypotheses, assume also `m > 0`,
  that the residue of `ζ_H` satisfies `IsRigidResidue`, that `ψ` is an
  additive character of `F` trivial on the maximal ideal with
  `ψ ∘ Tr_{E/F}` nontrivial on `O_E`, that `Λ_H` has open kernel, and that
  `Λ_H(k) = ψ_{β_H}(k) λ(N_{E/F}(det k))` on `K_a(E)` for a character `λ` of
  `Fˣ`. Here `ψ_{β_H}` is the character of `K_a(E)` attached to
  `ψ ∘ Tr_{E/F}` and `β_H = ϖ'^{1-2a} ζ_H`. Then `f₁` lies in the complex
  span of the supercuspidal coefficients `IsSupercuspidalCoefficient` of
  `GL_m(E)`.

## Proof

* `isLocallyConstant_cosetFun`: the function is right invariant under the
  image `U` in `G` of `ker Λ ∩ M'`. `U` is open because `J` is open. If
  `x ∈ J` and `w ∈ U`, then `Λ(xw) = Λ(x)` and `xwM' = xM'`; if `x ∉ J`, then
  `xw ∉ J`. So the function is constant on the open cosets `xU`.
* `transferTest_eq`: compare the two sides at `h`.
  * If `ι(h)` lies in the support of `φ`, then
    `h = ζ_H c k` with `c ∈ Fˣ` and `k ∈ K_a(E)`
    (`restrictionEmbedding_mem_testSet_iff`). The scalar rule
    `inductionTransferFactor_fieldScalar_mul` gives
    `Δ(h) = κ(c)^K Δ(ζ_H k)`. Write `k` as the image of `k₀ ≡ 1` modulo
    `ϖ'^a`. Then `ζ_H k₀` is integral and the residue of its restriction is
    that of `ζ_G` (`restrictionIntegral_mul_residue`). So
    `inductionTransferFactor_eq_of_separable` gives
    `Δ(ζ_H k) = Δ(ζ_H)`. Next, `ι(h) = ζ_G c ι(k)`
    (`restrictionEmbedding_zetaGL`, `restrictionEmbedding_fieldScalar`),
    so `φ(ι h) = Λ_G(ζ_G) Λ_G(c) Λ_G(ι k)`. On the other side, `h ∈ J_H`,
    `h M'_H = ζ_H M'_H` and `Λ_H(h) = Λ_H(ζ_H) Λ_H(c) Λ_H(k)`. The two
    hypotheses on `Λ_H` identify the products.
  * Otherwise `φ(ι h) = 0` (`testFun_ne_zero_iff`). If `h ∈ J_H` and
    `h M'_H = ζ_H M'_H`, then `h⁻¹ ζ_H = c k` with `c ∈ Fˣ` and `k ∈ K_a(E)`.
    So `h = ζ_H c⁻¹ k⁻¹` because scalars are central, and `ι(h)` would lie in
    the support. Hence both sides vanish.
* `isLocallyConstant_transferTest` combines `transferTest_eq` with
  `isLocallyConstant_cosetFun`. `J_H` is open (`isOpen_inducingGroup`) and
  `M'_H` is open since it contains `K_a(E)`.
* `transferTest_mem_span` combines `transferTest_eq` with
  `mem_span_isSupercuspidalCoefficient`, applied over `E` with the additive
  character `ψ ∘ Tr_{E/F}`, the twisting character `λ ∘ N_{E/F}` and
  `M' = M'_H`. `M'_H` contains `K_a(E)`. It also contains the scalar `ϖ'`,
  which is the image of `ϖ ∈ Fˣ`.

# The auxiliary matching pair over a general basis

This module assembles the auxiliary tests for Henniart–Herb, *Automorphic induction
for GL(n)*, Theorem 7.9 (printed p. 172), over general nonarchimedean local fields,
by a construction following their Appendix A.1–A.5 (printed pp. 185–189) with the
scalar support window and the counted Galois sum described in
`Langlands.BaseChange.AuxiliaryGroupTest` and
`Langlands.BaseChange.AuxiliaryMatchingAssembly`. Let `E/F` be an unramified cyclic extension
with generator `σ₀`. Let `b₀` be an integral `F`-basis of `E`, `b` an arbitrary
`F`-basis, `ι_b = restrictionEmbedding b m`, and `Q = basisChange b b₀ m`, so that
`ι_b(h) = Q ι_{b₀}(h) Q⁻¹` (`restrictionEmbedding_eq_basisChange`).

## Statements

Auxiliary facts:

* `isUnit_of_isRigidResidue`: an integral matrix whose residue satisfies
  `IsRigidResidue` is invertible.
* `valuation_eq_one_of_pow_eq_one`: an element of finite order has valuation `1`.
* `valuation_det_integralMap`: the determinant of an element of `GL_N(O_K)` has
  valuation `1`.
* `toUnits_comp_ker`: composing a circle-valued character with `Circle.toUnits` does
  not change its kernel.
* `continuous_normUnits`: for a finite extension with its module topology, the norm
  `Eˣ → Fˣ` is continuous.
* `isMulRightInvariant_generalLinear`: every Haar measure on `GL_n(K)`, `n > 0`, over a
  nonarchimedean local field is right invariant. It is a multiple of the right-invariant
  measure `RankinSelberg.generalLinearHaar` (`RankinSelberg.generalLinearHaarRightInvariant`).
* `glCentralizer_comm`: if `ι_b(γ)` is regular semisimple, the centralizer of `γ` in
  `GL_m(E)` is commutative.

The test on `GL_N(K)` after conjugation, for `φ(g) = testFun ζ … Λ (Q⁻¹ g Q)`:

* `conjTest_scalar_mul`: `φ(z g) = Λ(z) φ(g)` for scalars `z`.
* `conjTest_properties`: with the hypotheses of `testFun_mem_span`, and an irreducible
  residual characteristic polynomial of `ζ` in characteristic zero, `φ` lies in the
  span of supercuspidal coefficients, is locally constant, has compact support modulo
  the centre, and vanishes off the regular elliptic set.

The test on `GL_m(E)` and the matching input:

* `transferTest_basis`: `C Δ_b(h) φ(Q⁻¹ ι_b(h) Q) = C Δ_{b₀}(h) φ(ι_{b₀}(h))`.
* `conjHom Q`: the homomorphism `g ↦ Q⁻¹ g Q` (`conjHom_apply`).
* `continuous_entrywiseAut_moduleTopology`: for the module topology, the entrywise
  action of an algebra automorphism on `GL_n` is continuous.
* `conjCore Q ζ ϖ a`: the compact open subgroup `Q J Q⁻¹`, where
  `J = inducingCore ζ ϖ a`. Facts about it: `mem_conjCore`, `isCompact_conjCore`, and
  `valuation_det_of_mem_conjCore` (determinants have valuation `1`).
* `rigid_conjTestSet`, `conj_mem_conjTestSet`: rigidity and conjugation stability of
  the conjugated support `{g | Q⁻¹ g Q ∈ testSet ζ …}` with respect to `conjCore`.
* `isCompact_preimage_conjCore`: `{h | ι_b(τ h) ∈ Q J Q⁻¹}` is compact.
* `conjInput`: the `AuxiliaryMatchingInput` for the basis `b`. Its support is
  `{g | Q⁻¹ g Q ∈ ζ_G Fˣ K_a(F)}`, its subgroup is `Q J Q⁻¹`, and its Galois matrices
  are `galoisMatrixHom b m`. It assumes `κ` has kernel the norm group and is trivial on
  units.

The main result:

* `auxiliaryMatching_core`. Assume `F` has characteristic zero, `IsCyclicAlgebra σ₀ d`,
  and `m > 0`. Assume `b₀` is an integral basis, `ϖ` is a uniformizer of `F` whose image
  `ϖ'` is a uniformizer of `E`, and `|k_E| = |k_F|^d`. Assume `κ` has kernel
  `LocalClassField.normSubgroup F E` and is trivial on units. Assume `e₀ ≠ 0` with
  `σ₀(e₀) = (-1)^{m(d-1)} e₀`, `χ'` is a character of `Fˣ` with open kernel, and
  `μ_G`, `μ_H` are Haar measures. The required topological and measurable structures on
  the general linear groups are hypotheses. Then there are `φ` on `GL_{md}(F)` and `f`
  on `GL_m(E)` such that:
  * `φ` and `f` lie in the spans of supercuspidal coefficients, are locally constant,
    and have compact support modulo the scalars of `Fˣ`;
  * `φ(z g) = χ'(z)⁻¹ φ(g)` and `f(c g) = κ(c)^{m²·pairCount d} χ'(c)⁻¹ f(g)`;
  * `φ` vanishes off the regular elliptic elements, and `f(h) ≠ 0` implies that `ι_b(h)`
    is regular elliptic;
  * `φ` and `f` have matching orbital integrals (`AreKappaMatching b κ σ₀ e₀ μ_G μ_H`);
  * for some `γ` with `ι_b(γ)` regular elliptic, there are a right-invariant Haar
    measure on the centralizer of `γ` and a compatible quotient measure for which the
    orbital integral of `f` at `γ` is nonzero.

## Proof of `auxiliaryMatching_core`

1. *The element `ζ`.* `IsIntegralBasis.exists_rigid_pair` gives `ζ ∈ M_m(O_E)`. The
   residue of `ζ` satisfies `IsRigidResidue`. So does the residue of
   `ζ_G = ι_{b₀}(ζ)`, which has order `q_F^{md} - 1`. That residue therefore has an
   irreducible characteristic polynomial (`irreducible_charpoly_of_orderOf`), which is
   separable over the finite residue field. Both `ζ` and `ζ_G` are invertible.
2. *Characters.* Choose a level `a ≥ 1` with `exists_level_rootsOfUnity`, and an
   additive character `ψ` of `F` trivial on the maximal ideal but not on `O_F`
   (`exists_addChar_trivial_maximalIdeal`). Then `ψ ∘ Tr_{E/F}` is nontrivial on `O_E`
   (`IsIntegralBasis.exists_traceAddChar_ne_one`). `exists_inducingCharacter` gives
   `Λ_G` on the inducing group of `ζ_G`, with `Λ_G = χ'⁻¹` on scalars and
   `Λ_G = ψ_β · (λ ∘ det)` on `K_a(F)`, for some `λ` with open kernel. Evaluating
   `Λ_G` at scalars of `K_a(F)` gives the compatibility needed by
   `exists_extensionCharacter`. Since `λ ∘ N_{E/F}` has open kernel
   (`continuous_normUnits`), that theorem gives `Λ_H` on the inducing group of `ζ`.
   It satisfies `Λ_H(c) = χ'(c)⁻¹ κ(c)^{m²·pairCount d}` for `c ∈ Fˣ`. By
   `betaChar_restriction` and `determinant_restrictionEmbedding`,
   `Λ_H(k) = Λ_G(ι_{b₀} k)` on `K_a(E)`. These characters are made `ℂˣ`-valued with
   `Circle.toUnits`.
3. *The tests.* Put `φ(g) = testFun ζ_G … Λ_G (Q⁻¹ g Q)` and `D = conjInput …`. Let
   `f = D.auxiliaryTest σ₀ e₀ μ_G μ_H φ`, the Galois sum
   `f(h) = Σ_τ w_τ f₁(τ h)` of `f₁ = C Δ_b (φ ∘ ι_b)`. By `transferTest_basis`,
   `f₁ = C Δ_{b₀} (testFun ∘ ι_{b₀})`.
4. *Properties of `φ`.* These come from `conjTest_properties`. The central character
   comes from `conjTest_scalar_mul` and `Λ_G = χ'⁻¹` on scalars.
5. *Properties of `f`.* For `f₁`: span (`transferTest_mem_span`), local constancy
   (`isLocallyConstant_transferTest`), and the scalar rule
   (`inductionTransferFactor_fieldScalar_mul`, `restrictionEmbedding_fieldScalar`,
   `testFun_scalar_mul`). Also `f₁(h) ≠ 0` implies `h ∈ ζ_H Fˣ K_a(E)`
   (`restrictionEmbedding_mem_testSet_iff`), and `ι_b(h)` is then regular elliptic,
   as a conjugate of an element of the support. The results of `AuxiliaryGaloisTest`
   transfer all of this to the Galois sum `f`.
6. *Matching.* `AuxiliaryMatchingInput.kappaMatchAt_auxiliaryTest` applies at every
   `γ` with `ι_b(γ)` regular semisimple, using:
   * `κ ∘ det` is trivial on the centralizer
     (`kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding`);
   * the conjugacy lemma (a form of Lemma 1 of Henniart–Herb, A.2) is
     `exists_galois_conj_mem_testSet` for `b₀`, transported by `Q`;
   * `Δ_b` is invariant under conjugation and Galois action
     (`inductionTransferFactor_conj`, `inductionTransferFactor_entrywiseAut`, with
     `κ(-1) = 1`);
   * `φ` is supported in `D.S` (`testFun_ne_zero_iff`) and invariant under conjugation
     by `D.J` (`testFun_conj`).
7. *Nonvanishing at `γ₀ = ζ_H`.* `ι_b(γ₀)` is conjugate by `Q` to `ζ_G`, which lies in
   the support, so it is regular elliptic. The centralizer of `γ₀` is closed and
   commutative (`glCentralizer_comm`), so its Haar measure is right invariant. `μ_H` is
   right invariant (`isMulRightInvariant_generalLinear`), so
   `QuotientIntegration.compatibleMeasureExists` gives a compatible quotient measure.
   `Δ_b(γ₀) = Δ_{b₀}(γ₀)` is a value of `κ`, hence nonzero
   (`exists_inductionTransferFactor_eq`), and `φ(ι_b γ₀) ≠ 0`. The constant
   `C = μ_G(D.J) / r` is nonzero since `D.J` is compact open and
   `r = |D.baseSet| > 0`. `AuxiliaryMatchingInput.orbitalIntegral_galoisSum_ne_zero`
   concludes.

# The auxiliary test on `GL_N(K)`

Let `K` be a nonarchimedean local field with ring of integers `O`,
uniformizer `ϖ`, `ζ ∈ M_N(O)` invertible over `O`, `a ∈ ℕ`,
`J = Kˣ O[ζ]^× K_a` the inducing group (`inducingGroup ζ hϖ a`) and
`M = Kˣ K_a` as a subgroup of `J` (`levelSub`). The support of the auxiliary
test in this construction is the scalar coset `S = ζ M = ζ Kˣ K_a`
(`testSet`), and for a character `Λ` of `J` the test is `Λ · 1_S`
(`testFun Λ`), written as `g ↦ Λ(g) · [g M = ζ M]` on `J` and `0` off `J`.
For `a ≥ 1`, `S` is stable under conjugation by `J`, and when the residue of
`ζ` has an irreducible characteristic polynomial every element of `S` is
regular elliptic.

The construction follows Henniart–Herb, *Automorphic induction for GL(n)*,
Appendix A.1–A.2 (printed pp. 185–186): there the test is the restriction of
the coefficient of the inducing character to a set `S`, printed in A.2 as
`ζ U_{E'} (1 + ϖ^a End(O_{E'}))`, where `E'` is the unramified extension of
degree `N` and `U_{E'}` its unit group. The scalar window `Kˣ` in place of
`U_{E'}` is the choice made here: `S` lies in the support set of the rigidity
lemma `rigid_supportSet` (`testSet_subset_supportSet`), and its elements are
regular elliptic.

## Statements

* `zetaGL ζ hζ`: `ζ` as an element of `GL_N(K)` (`zetaGL_val`); it lies in
  `O[ζ]^×` (`zetaGL_mem_polyUnits`) and in `J` (`zetaGL_mem`).
* `principalCongruence_mem_levelSub`, `scalar_mem_levelSub`: `K_a` and the
  scalars lie in `M`.
* `testFun_of_mem`, `testFun_of_not_mem`: the values of the test.
* `mem_testSet_iff`: `g ∈ S` exactly when `g = ζ z k` with `z ∈ Kˣ` scalar
  and `k ∈ K_a`.
* `testFun_ne_zero_iff`, `support_testFun`: the support of `testFun Λ` is
  `S`.
* `exists_sub_one_eq_smul_of_mem_ker`: an element of the kernel of
  reduction modulo `ϖ^a` is `1 + ϖ^a B`.
* `exists_eq_smul_of_mem_testSet`: an element of `S` is
  `z · (ζ k₀)` with `z ∈ Kˣ` and `k₀ ≡ 1` modulo `ϖ^a`.
* `testSet_subset_supportSet`: `S` lies in the set `supportSet ζ ϖ a` of the
  rigidity lemma `rigid_supportSet`.
* For `a ≥ 1`: `mk_conj` (conjugation by `J` fixes the cosets of `M`),
  `conj_mem_testSet` (`S` is stable under conjugation by `J`) and
  `testFun_conj` (`testFun Λ (k⁻¹ x k) = testFun Λ x` for `k ∈ J`).
* `testFun_scalar_mul`: `testFun Λ (z g) = Λ(z) · testFun Λ g` for scalars
  `z ∈ Kˣ`.
* `testInvariance`, `isOpen_testInvariance`, `testFun_mul_right`,
  `isLocallyConstant_testFun`: if `Λ` has open kernel, the test is right
  invariant under the open subgroup `ker Λ ∩ M` of `GL_N(K)`, hence locally
  constant.
* `isCompact_quotientSupport_testFun`: the image of the support in
  `GL_N(K)` modulo the scalars is compact; it is the image of the compact set
  `ζ K_a`.
* `isRegularElliptic_of_mem_testSet`: if `K` has characteristic zero,
  `a ≥ 1`, and the residue of `ζ` has an irreducible characteristic
  polynomial, every element of `S` is regular elliptic.
* `testFun_mem_span`: if the residue of `ζ` satisfies `IsRigidResidue`,
  `a ≥ 1`, `ψ` is trivial on `ϖ O` and nontrivial on `O`, and `Λ` has open
  kernel and equals `ψ_β · (λ ∘ det)` on `K_a`, then `testFun Λ` lies in
  the span of supercuspidal matrix coefficients
  (`IsSupercuspidalCoefficient`).

## Proof

* The description of `S` follows from `QuotientGroup.eq`: `g M = ζ M` means
  `g⁻¹ ζ ∈ M`; scalars are central.
* For `k₀ = 1 + ϖ^a B`, the matrix `ζ k₀` satisfies
  `ζ k₀ - ζ = ϖ^a (ζ B)`, the defining congruence of `supportSet` with unit
  `1`.
* Since every subgroup of `J` containing `K_a` is normal with commutative
  quotient (`normal_of_principalCongruence_le`,
  `quotient_comm_of_principalCongruence_le`), conjugation by `J` fixes the
  cosets of `M`; and `Λ`, with values in a commutative group, is invariant
  under conjugation.
* Scalars lie in `J` and in `M`, so `z g M = g M`.
* For `w ∈ ker Λ ∩ M`, `Λ(x w) = Λ(x)` and `x w M = x M`; and `x w ∉ J` when
  `x ∉ J`.
* An element `ζ z k` of `S` has the same class modulo scalars as `ζ k`.
* Regular ellipticity: `g = z (ζ k₀)` and the residue of `ζ k₀` is that of
  `ζ`, since `k₀ ≡ 1` modulo `ϖ`; apply `isRegularElliptic_of_residue`.
* The expansion is `mem_span_isSupercuspidalCoefficient` with the subgroup
  `M` and the indicator of the coset `ζ M`.

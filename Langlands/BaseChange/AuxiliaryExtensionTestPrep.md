# Preparations for the auxiliary test on `GL_m(E)`

Let `E/F` be an extension of nonarchimedean local fields with an integral
`F`-basis `b` of `E` (`IsIntegralBasis b`), let `ϖ` be a uniformizer of `F`
whose image `ϖ'` in `E` is a uniformizer of `E`, and let
`ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)` be restriction of
scalars. This module records three compatibilities used to build the
auxiliary test on `GL_m(E)` of Henniart–Herb, *Automorphic induction for
GL(n)*, Appendix A.1 (printed pp. 185–186), from the test on `GL_{md}(F)`.

## Statements

* `subScalarMul Z H`: for a subgroup `Z` of `Lˣ` and a subgroup `H` of
  `GL_n(L)`, the subgroup of products `z h` of scalars `z ∈ Z` with
  `h ∈ H` (a subgroup because scalars are central). `mem_subScalarMul`
  unfolds membership, `le_subScalarMul` gives `H ≤ Z H`, and
  `scalar_mem_subScalarMul` gives `z ∈ Z H` for `z ∈ Z`.
* `betaChar_restriction`: for `ζ ∈ M_m(O_E)`, `a`, an additive character
  `ψ` of `F` trivial on the maximal ideal, and `k ∈ K_a(E)` (the principal
  congruence subgroup of level `a` of `GL_m(E)`), the value of the
  character `ψ_β` of `K_a(F) ⊂ GL_{md}(F)` attached to `ψ` and
  `β_G = ϖ^{1-2a} ι(ζ)` at `ι(k)` equals the value at `k` of the
  character `ψ_β` of `K_a(E)` attached to `ψ ∘ Tr_{E/F}` (`traceAddChar ψ`)
  and `β_H = ϖ'^{1-2a} ζ`. Here `ι(k) ∈ K_a(F)` by
  `restrictionEmbedding_mem_principalCongruence_iff`, and `ψ ∘ Tr_{E/F}` is
  trivial on the maximal ideal of `E` by `IsIntegralBasis.traceAddChar_eq_one`.
* `restrictionIntegral_mul_residue`: if `a ≥ 1` and `k₀ - 1 = ϖ'^a B` with
  `B ∈ M_m(O_E)`, then the restrictions of `ζ k₀` and of `ζ` to
  `M_{md}(O_F)` have the same residue.

## Proof

* `subScalarMul`: closure under products and inverses follows from the
  commutation of scalars with all matrices
  (`Matrix.GeneralLinearGroup.scalar_commute`).
* `betaChar_restriction`: both sides are `ψ` of a trace (`betaChar_apply`),
  `ψ(tr(β_G (ι(k) - 1)))` and `ψ(Tr_{E/F}(tr(β_H (k - 1))))`. The trace of
  the restriction of a matrix is the field trace of its trace
  (`AuxiliaryTransfer.trace_restrictionMatrixAlgHom`). Since `ϖ'` is the
  image of `ϖ` and restriction is `F`-linear and multiplicative, the
  restriction of `β_H (k - 1)` is `β_G (ι(k) - 1)`
  (`IsIntegralBasis.restrictionIntegral_map`).
* `restrictionIntegral_mul_residue`: by
  `IsIntegralBasis.restrictionIntegral_eq_smul_iff`, the restriction of
  `k₀ - 1` is `ϖ^a W` with `W` integral, so the restriction of `k₀` is
  `1 + ϖ^a W`, whose residue is `1` because `ϖ` has residue `0` and
  `a ≥ 1`. Restriction is a ring homomorphism, so the residue of the
  restriction of `ζ k₀` is that of `ζ` times `1`.

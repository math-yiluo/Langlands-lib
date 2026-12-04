# The character `ψ_β` of the principal congruence subgroup

Let `K` be a nonarchimedean local field with ring of integers `O = 𝒪[K]`
and uniformizer `ϖ`, and write `P_k = ϖ^k M_n(O)` (`powerLattice ϖ k`).
For an additive character `ψ : K → Circle` trivial on `ϖ O` and
`β ∈ P_{1-2a}` with `a ≥ 1`, the map `1 + Y ↦ ψ(tr(β Y))` is a character of
the principal congruence subgroup `K_a = 1 + P_a`. This is the character
`ψ_β` of Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1
(printed p. 185). Let `β = ϖ^{1-2a} ζ` with `ζ ∈ M_n(O)`, and assume that
`n` is nonempty, that the reduction of `ζ` satisfies `IsRigidResidue` and
that `ψ` is nontrivial on `O`. Then an element of `GL_n(K)` that intertwines
`ψ_β` lies in the inducing group. The residual assumption cannot be dropped:
for `ζ = 0`, whose reduction does not satisfy `IsRigidResidue`, the character
`ψ_β` is trivial and is intertwined by every element of `GL_n(K)`. The proofs
are internal.

## Statements

* `mul_mem_powerLattice`: `P_k P_l ⊆ P_{k+l}`.
* `trace_mul_mem_of_mem_powerLattice`: `tr(D Y) ∈ ϖ O` for `D ∈ P_{1-k}`,
  `Y ∈ P_k`.
* `sub_one_mem_of_mem_principalCongruence`: for `k ∈ K_a`, `k - 1 ∈ P_a`.
* `exists_mem_principalCongruence_of_mem_powerLattice`: for `a ≥ 1` and
  `Y ∈ P_a`, the matrix `1 + Y` is an element of `K_a`; its integral
  representative has reduction `1`, hence is invertible over `O`.
* `betaChar hϖ a ψ hψ β hβ` is the homomorphism `K_a → Circle`,
  `k ↦ ψ(tr(β (k - 1)))` (`betaChar_apply`). Multiplicativity follows from
  `k k' - 1 = (k - 1) + (k' - 1) + (k - 1)(k' - 1)` and
  `ψ(tr(β (k - 1)(k' - 1))) = 1`, since `(k - 1)(k' - 1) ∈ P_{2a}`.
* `smul_mem_powerLattice_neg`: `ϖ^k ζ ∈ P_k` for `ζ ∈ M_n(O)`.
* `mem_inducingGroup_of_intertwines`: let `n` be nonempty, let the
  reduction of `ζ` satisfy `IsRigidResidue`, and let `ψ` be nontrivial on
  `O`. If `x ∈ GL_n(K)` satisfies `ψ_β(x h x⁻¹) = ψ_β(h)` for all `h ∈ K_a`
  with `x h x⁻¹ ∈ K_a`, where `β = ϖ^{1-2a} ζ`, then `x ∈ inducingGroup`.
  For `Y ∈ P_a` with `x Y x⁻¹ ∈ P_a`, apply the hypothesis to `h = 1 + Y`:
  this gives the additive identity required by
  `exists_scalar_mul_mem_inducingCore_of_intertwines` of
  `Langlands.BaseChange.AuxiliaryTraceDuality`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Appendix A.1,
printed p. 185. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.

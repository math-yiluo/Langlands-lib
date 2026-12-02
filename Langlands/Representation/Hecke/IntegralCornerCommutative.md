# Commutativity of the Hecke algebra of the integral matrices of `GL_m`

Module `Langlands.Representation.Hecke.IntegralCornerCommutative`.

## Statement

Let `F` be a topological field with a valuation `v` and a uniformizing element `ϖ`
(`GeneralLinear.Iwasawa.IsUniformizingElement`), and let `GL_m(O)` denote the group
`GeneralLinear.Iwasawa.integralRange v m` of invertible matrices over the valuation ring.

* `Hecke.inverseTranspose_mem_integralRange`: the inverse transpose `g ↦ ᵗg⁻¹` preserves
  `GL_m(O)`.
* `Hecke.inverseTranspose_mem_doubleCoset_inv`: for every `x ∈ GL_m(F)` there are
  `k₁, k₂ ∈ GL_m(O)` with `ᵗx⁻¹ = k₁ x⁻¹ k₂`.
* `Hecke.HeckeAlgebra.Corner.mul_comm_of_integralRange`: if `GL_m(F)` is locally compact, `μ` is a
  regular Haar measure on it and `K` is a compact open subgroup whose elements are exactly the
  elements of `GL_m(O)`, then the Hecke algebra `Corner μ K` of `K`-bi-invariant compactly
  supported locally constant functions is commutative.

## Proof

The inverse transpose of the image of an invertible matrix over `O` is the image of its inverse
transpose over `O`, which gives the first statement. By the Cartan decomposition
(`GeneralLinear.Cartan.exists_cartan`) every `x` is `k₁ t k₂` with `k₁, k₂ ∈ GL_m(O)` and `t`
diagonal with entries powers of `ϖ`. The inverse transpose inverts `t`, so
`ᵗx⁻¹ = ᵗk₁⁻¹ · t⁻¹ · ᵗk₂⁻¹ = (ᵗk₁⁻¹ k₂) · x⁻¹ · (k₁ ᵗk₂⁻¹)`, which is the second statement.

The inverse transpose is a continuous automorphism `θ` of `GL_m(F)` with `θ⁻¹(K) = K`, hence it
preserves `μ` (`Hecke.measurePreserving_of_preimage_eq`), and it sends every element into the
`K`-double coset of its inverse. Gelfand's trick
(`Hecke.HeckeAlgebra.Corner.mul_comm_of_measurePreserving`) then gives commutativity.

## Origin

This is the classical commutativity of the spherical Hecke algebra of `GL_m` over a
nonarchimedean local field (Gelfand's trick with the transpose; see for instance Macdonald,
*Symmetric functions and Hall polynomials*, V.(2.3)–(2.4)). The Library proves the same theorem
for the `p`-adic field model as `Langlands.Unramified.sphericalHeckeAlgebra_mul_comm`; the present
module states it for an arbitrary valued field with a uniformizing element, so that it applies to
the completions of a number field.

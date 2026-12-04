# Gluing characters and expanding coset indicators

This module contains two group-theoretic tools used to build the inducing
characters of Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1
(printed pp. 185–186), and to write a test function supported on one coset
of the inducing group as a combination of matrix coefficients. Both results
are standard and the proofs are internal.

## Gluing

`exists_char_of_mul`: let `J`, `B`, `N` be subgroups of a group with
`B, N ≤ J`, such that every element of `J` is a product `b n` with `b ∈ B`,
`n ∈ N`, and `b⁻¹ n b ∈ N` for `b ∈ B`, `n ∈ N`. Let `θ : B → M` and
`χ : N → M` be homomorphisms to a commutative group `M` that agree on
`B ∩ N`, with `χ(b⁻¹ n b) = χ(n)`. Then there is a homomorphism `Λ : J → M`
with `Λ(b n) = θ(b) χ(n)`.

The value at `j = b n` does not depend on the decomposition: if
`b n = b' n'` then `b'⁻¹ b = n' n⁻¹` lies in `B ∩ N`, where `θ` and `χ`
agree. Multiplicativity follows from
`(b₁ n₁)(b₂ n₂) = (b₁ b₂)((b₂⁻¹ n₁ b₂) n₂)` and the invariance of `χ`. A
decomposition of each element is chosen with `choose`.

## Orthogonality

`indicator_eq_average`: in a finite commutative group `Q`, for `q₀, q ∈ Q`,

`[q = q₀] = |Q|⁻¹ ∑_ψ ψ(q₀⁻¹ q)`,

the sum running over the complex characters of `Q`, written as additive
characters `AddChar (Additive Q) ℂ`. This is Mathlib's
`AddChar.sum_apply_eq_ite` for the additive group `Additive Q`.
`toUnitsHom ψ` is the character `ψ` viewed as a homomorphism `Q → ℂˣ`, with
`toUnitsHom_apply` giving its values.

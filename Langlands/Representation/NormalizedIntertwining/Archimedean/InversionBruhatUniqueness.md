# Uniqueness of inversion coordinates modulo upper triangular matrices

Let `F` be `ℝ` or `ℂ` (any `RCLike` field). Let `B` be a block shape of `N`, `σ` a permutation of its blocks, `w = weylRepresentative F B σ` the Weyl representative, and `n(x) = inversionRadical F B σ x` the unipotent element with inversion coordinates `x`. All four are defined in `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`. Let `T` be the group of invertible upper triangular matrices. This module shows that distinct coordinates `x` give distinct cosets `T w⁻¹ n(x)`.

- `eq_one_of_mem_inversionUnipotent_of_isUpperTriangular`: let `τ` be a permutation of `Fin N` and `m` an element of `inversionUnipotent F τ = U ∩ τ U⁻ τ⁻¹` (from `Langlands.Group.GL.InversionUnipotentHaar`). If `t(τ)⁻¹ m t(τ)` is upper triangular, where `t(τ) = titsLift F τ` is the Tits lift, then `m = 1`.

  Proof. Write `t(τ) = P S`, where `P` is the permutation matrix and `S` is the diagonal Tits sign. Membership gives that `P⁻¹ m P` is lower unipotent. It also equals `S (t(τ)⁻¹ m t(τ)) S⁻¹`, which is upper triangular. A matrix that is both lower unipotent and upper triangular is the identity.

- `inversionRadical_mem_inversionUnipotent B σ x`: `n(x)` lies in `inversionUnipotent F (B.blockPermutation σ⁻¹)`. The proof uses `inversionRadical_piCongrLeft` from `TransferCombinatorics`.

- `inversionRadical_injective B σ`: the map `x ↦ n(x)` is injective. The proof uses the same identification.

- `eq_of_isUpperTriangular_weyl_inversionRadical B σ`: if `(w⁻¹ n(x)) (w⁻¹ n(x'))⁻¹` is upper triangular, then `x = x'`.

  Proof. Since `w = t(B.blockPermutation σ⁻¹)`, the product equals `t⁻¹ m t` with `m = n(x) n(x')⁻¹ ∈ U ∩ τ U⁻ τ⁻¹`. The first result gives `m = 1`, and injectivity gives `x = x'`.

# The zero Levi of a minimal parabolic pair is compact

For a parabolic pair `P` with split component `𝔞`, `P.leviSubgroup` is the centralizer
`Z_G(A) = {g | Ad(g) H = H for H ∈ 𝔞}` and `P.zeroLeviSubgroup` is the group
`M = ⁰Z_G(A)` of elements `m ∈ Z_G(A)` with `χ(m)² = 1` for every continuous homomorphism
`χ : Z_G(A) → ℝˣ`. The pair is minimal (`ParabolicPair.IsMinimal`) when every `†`-fixed element
of `𝔤` that commutes with `𝔞` lies in `𝔞`. This module proves that, for a minimal pair, `M` is
the centralizer of `𝔞` in `K`, so that `M` is compact. For a minimal parabolic subgroup
`P = M A N` this is the familiar description of `M` as `Z_K(𝔞)`.

## Results

- `ParabolicPair.mem_maximalCompact_of_mem_zeroLeviSubgroup`: for a minimal pair, every
  `m ∈ M` lies in `K = R.maximalCompact`.
- `ParabolicPair.zeroLeviSubgroup_eq_leviSubgroup_inf_maximalCompact`: for a minimal pair,
  `M = Z_G(A) ∩ K`.
- `ParabolicPair.isCompact_zeroLeviSubgroup` and `ParabolicPair.compactSpace_zeroLeviSubgroup`:
  for a minimal pair, `M` is compact.

## Proofs

Let `z ∈ M`, regarded as an element of `Z_G(A)`. The Library's polar decomposition of
`Z_G(A)` (module `ParabolicLanglands`) supplies `Y = ½ log(z† z)` (`ParabolicPair.leviLog`), a
`†`-fixed element of the Lie algebra `𝔩` of `Z_G(A)` (`ParabolicPair.dagger_leviLog`,
`ParabolicPair.leviLog_mem_leviLie`), with `k = z exp(-Y) ∈ K`
(`ParabolicPair.mul_leviExp_inv_mem_maximalCompact`).

1. `Y` lies in `𝔤`, is `†`-fixed and commutes with `𝔞`, so minimality gives `Y ∈ 𝔞`.
2. `k` lies in `Z_G(A) ∩ K`, and every continuous character `χ` of `Z_G(A)` satisfies
   `χ(k)² = 1` there (`ParabolicPair.sq_eq_one_of_mem_maximalCompact`, since `Z_G(A) ∩ K` is
   compact). So `k ∈ M`.
3. Hence `exp Y = k⁻¹ z ∈ M`. Since `Y ∈ 𝔞`, the Library's
   `ParabolicPair.eq_zero_of_leviExp_mem_zeroLeviSubgroup` (`exp 𝔞 ∩ M = 1`) gives `Y = 0`, and
   then `z = k ∈ K`.

The reverse inclusion `Z_G(A) ∩ K ⊆ M` is step 2 again. Compactness follows: `K` is compact
(`RealReductiveGroup.isCompact_maximalCompact`) and `Z_G(A)` is closed
(`ParabolicPair.isClosed_leviSubgroup`).

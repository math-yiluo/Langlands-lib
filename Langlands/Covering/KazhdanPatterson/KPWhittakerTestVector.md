# Test vectors separating the Jacquet integrals

This module proves Lemma I.3.1 of Kazhdan and Patterson (*Metaplectic forms*, §I.3, statement
printed p. 74, PDF p. 41, proof printed p. 75, PDF p. 42), in the form used as item 4 of
`KPWhittakerIntegralStatement`. The main theorem is `exists_kpWhittakerTestVector`. Let `g` lift the
longest permutation matrix and let `μ` be a Haar measure on the lifted upper unipotent group `Ũ`.
For each `η` in the covered torus `H̃` there is a vector `f` of the genuine normalized principal
series `P.principalSeries hn` such that, for every `η'`,
`∫ kpWhittakerIntegrand hn P ψ η' g f u dμ(u) ≠ 0 ↔ η'⁻¹ η ∈ P.subgroup`.
Here `σ` is any central two-cocycle on `GL_{m+1}(F)` with values in `μ_n(F)`. No torus formula and
no convergence condition is used: the vector has compact support on `Ũ`.

## Cell functions

Let `P` be a subgroup of a group `G`, `ρ` a representation of `P` on `V`, `x₀ ∈ G`, `L` a
subgroup of `G` and `v ∈ V`.

- `parabolicCellFunction P ρ x₀ L v` is the function on `G` that is `ρ(p) v` at `p x₀ l`
  (`p ∈ P`, `l ∈ L`) and `0` off the double coset `P x₀ L`.
- Suppose `ρ(p) v = v` whenever `x₀⁻¹ p x₀ ∈ L`. Then the value does not depend on the
  factorization (`parabolicCellFunction_eq`). The function vanishes off the double coset
  (`parabolicCellFunction_eq_zero`). It is left `P`-covariant, `C(p y) = ρ(p) C(y)`
  (`parabolicCellFunction_mul`), and right `L`-invariant (`parabolicCellFunction_mul_right`).

## Geometry of the big cell

- `weylLong_conj_mem_parabolic`: conjugating a lower triangular matrix by the long Weyl element
  gives an upper triangular matrix. The proof compares entries with
  `GeneralLinear.weylLong_conjugate_entry`.
- `projection_conj_of_weylLong`: for a lift `g` of the longest permutation matrix, the projection
  of `g⁻¹ x g` is `w₀ x̄ w₀`, where `x̄` is the projection of `x` and `w₀` is `weylLong`.
- `eq_one_of_conj_mem_kpBorel`: if `z ∈ Ũ` and `g⁻¹ z g` lies in the lifted upper triangular group
  `kpBorel σ`, then `z = 1`. The projection of `z` is upper unipotent. Its conjugate by `w₀` is
  upper triangular, so it is also lower triangular; hence it is `1`
  (`GeneralLinear.matrix_eq_one_of_triangular`). Then `z = 1` because `Ũ` is the image of a
  splitting over the upper unipotent group (`kpUpperUnipotentLift_projection`).
- `mem_kpLevelSubgroup_of_eq`: let `L` be a good level (`IsKPGoodLevel σ D hn a`, with
  `L = kpLevelSubgroup σ D a`). If `g⁻¹ u = p g⁻¹ l` with `u ∈ Ũ`, `p ∈ kpBorel σ` and `l ∈ L`, then
  `u ∈ L`. The proof factors `l = l₁ t w` by `IsKPGoodLevel.factor` with the empty set of simple
  roots. Here `l₁` lies in the split lower unipotent part, `t` in the torus preimage and `w` in
  `L ∩ Ũ`. Then `g⁻¹ (l₁ t) g ∈ kpBorel σ` by `weylLong_conj_mem_parabolic`, so `g⁻¹ (u w⁻¹) g`
  lies in `kpBorel σ`. By `eq_one_of_conj_mem_kpBorel`, `u = w ∈ L`.

## The torus vector

Let `Ω = P.subgroup` and let `ω = P.character`.

- `kpTorusTestFunction P η` is the function `x ↦ ω(x η⁻¹)` on the coset `Ω η` of the covered
  torus, and `0` elsewhere.
- `kpTorusTestFunction_ne_zero_iff`: its value at `x` is nonzero exactly when `x⁻¹ η ∈ Ω`. This
  uses the normality of `Ω` (`P.subgroup_normal`) to pass between `x η⁻¹ ∈ Ω` and `x⁻¹ η ∈ Ω`.
- `exists_kpTorusTestVector`: the function is a vector `φ_η` of the torus representation
  `P.torusRepresentation`. It is covariant under `Ω` by `ω`, and it is smooth because `Ω` is open
  of finite index and `ω` has open kernel (`BushnellKutzko.isSmooth_coind_of_finiteIndex`).

## The vector of the principal series

- `kpBorelInducing_torus_apply`: an element `m₀` of the covered torus acts on the torus
  representation, inflated to the lifted Borel subgroup and normalized, by
  `(ρ(m₀) w)(l) = δ^{1/2}(m₀) w(l m₀)`.
- `exists_kpCellVector`: let `L` be an open subgroup and `φ` a torus vector fixed by every `p` in
  the lifted Borel subgroup with `x₀⁻¹ p x₀ ∈ L`. Then some `f` has scalar value
  `δ^{1/2}(t) φ(t)` at `t x₀ l` for `t` in the covered torus and `l ∈ L`, and `0` off the double
  coset `B̃ x₀ L`. Its scalar values are `y ↦ C(y)(1)` for the cell function `C` of `φ` (with `ρ`
  the normalized inducing representation of the lifted Borel subgroup). This function is
  left `Ũ`-invariant (`kpBorelInducing_apply_of_mem`), `Ω`-covariant by `δ^{1/2} ω` and right
  `L`-invariant. Then `P.exists_scalarValue_eq` realizes it as the scalar values of a vector of
  the principal series.

## Proof of Lemma I.3.1

In `exists_kpWhittakerTestVector`, take `φ = φ_η`.

1. `isSmooth_kpBorelInducing` gives an open subgroup of the lifted Borel subgroup fixing `φ`.
   `isOpen_ker_kpWhittakerCharacter` gives an open kernel of `θ`.
2. `exists_isKPGoodLevel_subset` gives a good level `L` with `g L g⁻¹` inside that stabilizer and
   `L ∩ Ũ` inside the kernel of `θ`. Let `f` be the vector of `exists_kpCellVector` for
   `x₀ = g⁻¹` and this `L`.
3. On `L ∩ Ũ` the integrand at `η'` is constant: `θ(u) = 1`, and the scalar value at
   `η' g⁻¹ u` is `δ^{1/2}(η') φ_η(η')`. Off `L`, `η' g⁻¹ u` is not in `B̃ g⁻¹ L` by
   `mem_kpLevelSubgroup_of_eq`, so the integrand vanishes.
4. Hence the integral is `μ(L ∩ Ũ) · δ^{1/2}(η') φ_η(η')`
   (`integral_indicator_const`). The volume is positive and finite because `L ∩ Ũ` is open and
   compact (`isCompact_kpLevelSubgroup`). The half modulus is nonzero. So the integral is nonzero
   exactly when `φ_η(η') ≠ 0`, that is when `η'⁻¹ η ∈ Ω`.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
§I.3: Lemma I.3.1, statement printed p. 74 (PDF p. 41) and proof printed p. 75 (PDF p. 42). The
source takes `f_η` supported on `B̃_* η L w₀` with value `(ω'μ)(b)` at `b η l w₀`, for coset
representatives `η` of `H̃_*\H̃`. In its proof the integral is written with `w₀` in place of
`w₀⁻¹`. The vector here plays the role of `f_η`, for every `η`. Its scalar values vanish off
`B̃_* η g⁻¹ L`, where `B̃_* = Ũ Ω`. At `b η g⁻¹ l`, with `b ∈ Ω` and `l ∈ L`, the scalar value is
`δ^{1/2}(η) · (ω δ^{1/2})(b)`, the value of the source's `f_η` times the constant `δ^{1/2}(η)`.
As in the source, the integral at `η'` is a volume times a value of the inducing character, or
zero.

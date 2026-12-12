# The opposite parabolic pair

`ParabolicPair.opposite P` reverses the regular element of `P`. This module records how the
data of `P.opposite` compare with those of `P`, and the two covariance computations used for
the opposite intertwiner.

## Contents

- `mem_opposite_positiveRoots_iff`, `finrank_rootSpace_neg`, `opposite_rho`
  (`P.opposite.rho = -P.rho`): the positive roots of the opposite pair are the negatives of
  those of `P`, root spaces of `α` and `-α` have the same dimension, so the half-sums are
  opposite.
- `opposite_nilradical`, `opposite_nilradicalSubgroup`: the nilradical subgroup of
  `P.opposite` is `N̄ = P.coverNbar (MonoidHom.id G)`.
- `exists_compact_levi_opposite`: every `g ∈ G` is `k z n̄` with `k ∈ K`, `z ∈ Z_G(A) = MA` and
  `n̄ ∈ N̄` (Iwasawa-type decomposition for the opposite pair).
- `inner_apply_mul_levi`, `inner_opposite_apply_mul`: for smooth vectors `F` of the
  induction from `P` and `F'` of the induction from `P.opposite`,
  `⟪w, F(y z)⟫ = e^{-(ν+ρ)(H)} ⟪σ(m_z) w, F(y)⟫` and
  `⟪w, F'(y z n̄)⟫ = e^{-(ν-ρ)(H)} ⟪σ(m_z) w, F'(y)⟫`, with `H` the split coordinate of `z`;
  `σ` is unitary, so `σ(m)⁻¹` moves to the left slot as `σ(m)`.
- `integral_inner_apply_mul_levi_mul`: if conjugation by `z` maps Haar measure `μ` on `N̄` to
  `e^{-2ρ(H)} μ` (`OppositeRadicalConjugationStatement`), then
  `∫ ⟪w, F(y z n̄₀ n̄)⟫ dμ = e^{-(ν-ρ)(H)} ∫ ⟪σ(m_z) w, F(y n̄)⟫ dμ`.

The last identity is the computation of Wallach, *Real Reductive Groups I* (1988), §5.3.3,
printed p. 146: substituting `n̄ ↦ z n̄ z⁻¹` multiplies `dn̄` by `a^{-2ρ}`, and the covariance
of `F` under `z` contributes `a^{-(ν+ρ)}`, so the integral transforms as a vector of the
induction from the opposite parabolic with the same parameter `ν`.

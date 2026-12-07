# The induced law of the Borel intertwining integrals

Module `Langlands.Covering.GenuineBorelIntertwiningTorusLaw`, namespace
`Langlands.Covering.GenuineAutomorphic`.

The Borel intertwining integral `borelIntertwiningIntegral U μ w f g` of
`GenuineBorelConstantTerm.lean` integrates `Y ↦ f(s(P_w)⁻¹ ñ(Y) g)` over the coordinates `Y` of
`N_w = N ∩ P_w N⁻ P_w⁻¹`. The induced law `IsBorelInducedLaw p U M hM χ f` of
`GenuineEisensteinSeries.lean` asks that `f(m e) = χ(m) δ_B^{1/2}(m) f(e)` for `m` in a subgroup
`M` of the preimage of the Borel subgroup, and that `f` be left invariant under the lifted
unipotent radical. This module proves that `I_w f` satisfies the induced law for `M` and the
conjugate character `χ'(m) = χ(s(P_w)⁻¹ m s(P_w))` whenever `f` satisfies it for `M` and `χ`,
provided `M` lies in the preimage of the diagonal torus. The result holds for every Weyl element
`w` and needs no integrability hypothesis: where the integrand is not integrable, both sides are
`0`.

## Setting

- `p : E →* GL_r(𝔸_K)` has central kernel killed by a positive integer `n`, and
  `s : GL_r(K) →* E` lifts the rational embedding (a `UnipotentLiftFamily p s` is given).
- `l` is a homomorphic lift of the adelic upper unitriangular group compatible with the block
  lifts of `U` (`IsCompatibleBorelLift U l`).
- `μ` is a σ-finite additive Haar measure on `𝔸_K` with the Borel σ-algebra.
- `M ≤ borelPreimage p` and `M ≤ borelTorusPreimage p` (every `m ∈ M` satisfies `p m = diag(t)`
  for some ideles `t_i`), and `IsConjugateCharacter (s (permGL K w)) χ χ'` (so `s(P_w)`
  normalizes `M`).
- `ρ = borelRho r`, with `ρ_i = (r - 1 - 2i)/2` for `i = 0, …, r - 1`, and `|·|` is the idelic
  absolute value `IdeleAbsoluteValue.full K`.

## Definitions

- `borelTorusPreimage p`: the preimage under `p` of the adelic diagonal torus, the range of
  `GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)`.

## Results

- `mem_borelTorusPreimage_iff`: `e ∈ borelTorusPreimage p` if and only if `p e = diag(t)` for some
  ideles `t_i`.
- `borelTorusPreimage_le_borelPreimage`: the preimage of the diagonal torus lies in the preimage
  of the Borel subgroup.
- `permGL_inv_mul_diagonalMatrixUnits_mul`: for the permutation matrix `P_w` with
  `P_w e_b = e_{w b}` (`GroupScheme.GeneralLinear.permGL`), `P_w⁻¹ diag(t) P_w = diag(t ∘ w)`.
- `sum_positiveRoots_comp_perm_add`: for `x : Fin r → ℝ`,
  `∑_{i<j} (x_{w i} - x_{w j}) + 2 ∑_{(i,j) ∈ N_w} (x_i - x_j) = ∑_{i<j} (x_i - x_j)`, where
  `(i, j) ∈ N_w` means `i < j` and `w⁻¹ j < w⁻¹ i` (`UnitriangularPatternEntry (weylMinusPattern
  w⁻¹)`).
- `prod_rpow_borelRho_comp_perm_mul`: for positive reals `a_i`,
  `∏_i a_{w i}^{ρ_i} · ∏_{(i,j) ∈ N_w} a_i / a_j = ∏_i a_i^{ρ_i}`.
- `parabolicHalfCharacter_borelDiagonal`: the half modulus of the diagonal matrix with idele
  entries `t` is the positive real number `∏_i |t_i|^{ρ_i}`. The Library's
  `norm_parabolicHalfCharacter_borelDiagonal` gives its absolute value.
- `borelHalfModulus_of_map_eq_diagonal`: the same for `borelHalfModulus p` at an element of the
  cover lying over `diag(t)`.
- `borelIntertwiningIntegral_torus_mul`: under the hypotheses of the setting, if
  `f (m * e) = χ m * δ_B^{1/2}(m) * f e` for all `m ∈ M` and `e`, then
  `borelIntertwiningIntegral U μ w f (m * g) = χ' m * δ_B^{1/2}(m) * borelIntertwiningIntegral U μ w f g`
  for all `m ∈ M` and `g`.
- `isBorelInducedLaw_borelIntertwiningIntegral`: under the hypotheses of the setting,
  `IsBorelInducedLaw p U M hM χ f` implies
  `IsBorelInducedLaw p U M hM χ' (borelIntertwiningIntegral U μ w f)`.

## Proofs

**Permutation matrices.** `P_w⁻¹ D P_w = D'` is equivalent to `D P_w = P_w D'`. Both sides have
entry `t_a` at `(a, b)` when `a = w b`, and `0` otherwise.

**The root sums.** All three sums are written as sums over `Fin r × Fin r` of terms
`[condition] (x_a - x_b)`. Reindexing by `(i, j) ↦ (w i, w j)` turns the first sum into the sum
over pairs with `w⁻¹ a < w⁻¹ b`. Such a pair has `a < b` or `b < a`. Swapping the coordinates
shows that the part with `b < a` is minus the sum over `N_w`. A pair with `a < b` has
`w⁻¹ a ≠ w⁻¹ b`, so the sum over `a < b` splits into the pairs with `w⁻¹ a < w⁻¹ b` and the pairs
of `N_w`. The identity follows by comparing the summands case by case.

**The half modulus.** Taking logarithms, `prod_rpow_borelRho_comp_perm_mul` becomes
`∑_i ρ_i x_{w i} + ∑_{N_w} (x_i - x_j) = ∑_i ρ_i x_i` for `x_i = log a_i`. This follows from
`sum_positiveRoots_comp_perm_add` and the Library's `sum_positiveRoots`
(`∑_{i<j} (x_i - x_j) = ∑_i 2 ρ_i x_i`), applied to `x` and to `x ∘ w`. For
`parabolicHalfCharacter_borelDiagonal`, the diagonal matrix is the image of the Levi element
`BlockShape.singletonLevi (Adeles K) t`, where the half character is the square root of a
nonnegative real number (`coe_leviHalfCharacter`). So the value is a nonnegative real number and
equals its absolute value.

**The torus law.** Let `m ∈ M` lie over `diag(t)` and `σ = s(P_w)`. Since `σ` normalizes `M`,
`m₀ = σ⁻¹ m σ` lies in `M`, and `χ'(m) = χ(m₀)` (`IsConjugateCharacter.apply_eq`). The
projection of `σ` is `P_w` (`UnipotentLiftFamily.map_rational`, `permGL_eq_permutation`,
`CuspidalPairEisenstein.rational_permutation`), so `m₀` lies over `diag(t ∘ w)`. The law of `f`
at `m₀` is the hypothesis of `borelIntertwiningIntegral_diagonal_mul` with
`c = χ(m₀) δ_B^{1/2}(m₀)`. That theorem gives
`I_w f (m g) = χ'(m) ∏_i |t_{w i}|^{ρ_i} ∏_{N_w} |t_i| / |t_j| · I_w f (g)`, and
`prod_rpow_borelRho_comp_perm_mul` identifies the factor with `δ_B^{1/2}(m) = ∏_i |t_i|^{ρ_i}`.
The unipotent part of the induced law is `borelIntertwiningIntegral_unipotentLift_mul`.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition II.1.2,
printed p. 110, state that `I_w(f₀)(g) = ∫_{N_w(𝔸)} f₀(w⁻¹ n g) dn` maps `𝓕(ω)` to `𝓕(ʷω)`.
This module proves the transformation-law part of that claim on the cover, for a subgroup `M` of
the preimage of the diagonal torus normalized by the lifted Weyl element and a character `χ` of
`M`.
It proves nothing about the continuity, archimedean smoothness or finite level of `I_w f`, which
the space `borelInducedFunctions` also requires.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

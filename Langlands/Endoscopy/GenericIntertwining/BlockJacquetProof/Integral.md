# Equivariance of the block Jacquet integral

This module proves that the Jacquet integral of
`Langlands.Endoscopy.GenericIntertwining.BlockModels.jacquetCell` transforms by the
standard Whittaker character under right translation by the upper unipotent group,
whenever it converges absolutely. This is the formal counterpart of the familiar
computation behind AGIKMS §1.8 (and Jacquet's original treatment of the integral):
for `u` upper unipotent, write `u = m n₀` with `m` in the Levi `M'` of the reversed
block parabolic and `n₀` in its radical `N'`; then
`∫_{N'} ω(f(w⁻¹ n u)) χ(n)⁻¹ dn = χ(u) ∫_{N'} ω(f(w⁻¹ n)) χ(n)⁻¹ dn`.

## Conventions

`w = long F B` is the Tits lift of the block reversal, `χ = entrywiseCharacter ψ N`,
`N' = B.reverse.unipotentSubgroup`, `M' = B.reverse.leviSubgroup`, and `ω` is a
functional on the block tensor which is equivariant for the Levi upper unipotent
group with the character `leviWhittakerCharacter B ψ` at parameter `0`.

## Levi character compatibility

- `long_eq_reverseMatrix`: `w = R⁻¹ S`, with `R = B.reverseMatrix` and `S` the
  diagonal Tits sign matrix of the block reversal.
- `titsSign_block`, `long_conj_entry`: the Tits signs are constant on each block of
  `B` (Library lemma `titsExponent_eq_of_blockIndex_eq`), so on the diagonal blocks
  conjugation by `w` agrees entrywise with conjugation by `R`.
- `long_conj_mem_levi`, `reverse_conj_mem_parabolic`: `w⁻¹ x w` lies in the Levi of
  `B` and `R x R⁻¹` lies in the parabolic of `B`, for `x ∈ M'`.
- `reverseStabilizer`, `longLevi`, `leviBlock_longLevi`, `longLevi_mem`: for `x`
  upper unipotent in `M'`, `x` lies in the open stabilizer of
  `Langlands.Whittaker.openStabilizerEquiv`, and the blocks of `w⁻¹ x w` are the
  blocks computed there; in particular they are upper unipotent.
- `leviWhittakerCharacter_longLevi`: the Levi Whittaker character of `w⁻¹ x w` equals
  `χ(x)`, from `Whittaker.openStabilizerEquiv_character`.

## Unipotent Levi points

- `mem_commonNormKernel_of_unipotent`: a Levi point whose blocks are upper unipotent
  has block determinants `1`.
- `half_levi_eq_one`: the half modulus of the standard parabolic is trivial on such
  points (`closedHalfCharacter_eq_one_of_mem_commonNormKernel`; the case `N = 0` is
  trivial since the group is trivial).
- `leviAction_of_unipotent`: the unramified twist by the parameter `s` is trivial on
  such points (`inducingAction_eq_twist`), so the Levi action at `s` equals that at `0`.
- `eval_levi_mul`: a section `f` of `(standard F B).ind (leviAction F B π s)` satisfies
  `f(m g) = (leviAction F B π 0 m) f(g)` for such `m`.
- `functional_leviAction`: `ω` multiplies by the Levi Whittaker character.

## Decomposition of `u` and the change of variables

- `index_strictMono`, `leviBlock_mem_upperUnipotent`: the diagonal blocks of an
  upper unipotent Levi point are upper unipotent.
- `closedRestrictCharacter_eq_one`: the Haar modulus of the Levi of any block shape on
  its radical is trivial at upper unipotent points, deduced from the half modulus by
  `HaarModulus.halfCharacter_ker`.
- `reverseLeviPart u` is the `M'`-component of `u` in the reversed parabolic, and
  `reverseRadicalPart_mem` shows `m⁻¹ u ∈ N'`; `reverseLeviPart_mem_upperUnipotent`
  shows that `m` is upper unipotent, since `N'` lies in the upper unipotent group.
- `shiftEquiv u` is the measurable equivalence `n ↦ m⁻¹ n u` of `N'`, the composite of
  conjugation by `m⁻¹` (`HaarModulus.normalizerConj`) and right translation by `m⁻¹ u`.
- `map_normalizerConj_eq_self`: a Haar measure on a closed subgroup is invariant under
  conjugation by a normalizer element of trivial modulus, for any Borel measurable
  structure (the measurable structure is first identified with the Borel one).
- `measurePreserving_shiftEquiv`: the measure of `jacquetCell` is preserved by
  `shiftEquiv u`; it is Haar, regular (second countable and locally compact), and right
  invariant (`conjugatedRadicalMeasure_isMulRightInvariant`).

## The integrand and the integral

- `integrand_ind`: with `m` the reversed Levi part of `u`,
  `integrand(ind(u) f)(n) = χ(u) · integrand(f)(m⁻¹ n u)`. Indeed
  `w⁻¹ n u = (w⁻¹ m w) · w⁻¹ (m⁻¹ n u)`, the factor `w⁻¹ m w` contributes `χ(m)` through
  `ω`, and `χ(n) = χ(m) χ(m⁻¹ n u) χ(u)⁻¹`.
- `hasIntegral_ind`: if the integrand of `f` is integrable with integral `a`, then the
  integrand of `ind(u) f` is integrable with integral `χ(u) a`.

# Determinant-power twists of induction between covered standard Levi subgroups

This module shows that normalized induction from one covered standard Levi
subgroup of a Kazhdan–Patterson cover of `GL_r` to a larger one does not change
irreducibility when the inducing representation is twisted by an ambient
character trivial on the determinant-power subgroup. The argument is the
twisting identity `i_P^G(σ ⊗ χ|_M) ≅ (i_P^G σ) ⊗ χ`, applied inside a covered
Levi subgroup. Here `χ` is a smooth character of the whole group that is trivial
on the radical of `P`. The identity is the case of a one-dimensional
representation in the Mackey isomorphism for induction (Renard, III.2.11).
The module applies it to the determinant twists of Kaplan, Lapid and Zou
(§4.1, induction in §5.1).

## Declarations

- `Aubert.General.leviNormalizedInduction_isIrreducible_characterTwist_iff`
  is the general Levi-in-Levi statement. Take a locally compact
  nonarchimedean group `G`, a closed subgroup `M`, subgroups `L ≤ M` and `Q`,
  `N` with `Q ∩ M = (L ∩ M) ⋉ (N ∩ M)`, and `N` closed. Let `χ` be a smooth
  character of `G` trivial on `N`. Then the induction
  `leviNormalizedInductionFunctor` from `L` to `M` of `A ⊗ χ|_L` is
  irreducible if and only if the induction of `A` is irreducible.
- `eq_one_of_mem_kpStandardUnipotent`: a homomorphism on the cover that is
  trivial on `determinantPowerPreimage σ n` is trivial on each lifted standard
  unipotent radical `kpStandardUnipotent σ D hn I`.
- `kpLeviInduction_isIrreducible_characterTwist_iff` gives the same criterion
  for `kpLeviInduction σ D hn hIK` from `M̃_I` to `M̃_K`, for a smooth
  character of the cover trivial on `Ũ_I`.
- `kpShapeLeviDeterminantPowerTwistIso` is the isomorphism, for a block shape
  `B` with `kpRootShape r I = B`, a genuine representation `τ` of the covered
  Levi `leviPreimage B σ` and a smooth character `χ` of the cover trivial on
  the determinant-power preimage, between the pullback along
  `kpShapeLeviEquiv` of the twist
  `coveredLeviDeterminantPowerTwist B n σ D ε χ hχ` of `τ` and the twist of
  the pullback of `τ` by the restriction of `χ` to `M̃_I`.
- `kpLeviInduction_isIrreducible_determinantPowerTwist_iff` is the form used
  for genuine Levi representations. For `I ⊆ K`, a block shape `B` with
  `kpRootShape r I = B`, a genuine representation `τ` of the covered Levi
  `leviPreimage B σ` and a smooth character `χ` of the cover trivial on the
  determinant-power preimage, let `τ'` be the twist
  `coveredLeviDeterminantPowerTwist B n σ D ε χ hχ` of `τ`. Then
  `kpLeviInduction` of `τ'`, read on `M̃_I` through `kpShapeLeviEquiv`, is
  irreducible if and only if `kpLeviInduction` of `τ` is irreducible.

## Proof

The general statement unfolds `leviNormalizedInductionFunctor` into a
transport along `L.subgroupOf M ≃ₜ* L` followed by normalized induction inside
`M`. On the transported object the twist by `χ|_L` is the twist by the
restriction of `χ|_M` to `L.subgroupOf M`. The two representations agree
pointwise, which gives an isomorphism on one carrier. The published
`normalizedInduction_isIrreducible_characterTwist_iff` in
`Langlands.Representation.Aubert.General.CharacterTwistEquivalences` then
applies to `χ|_M`, which is trivial on `N.subgroupOf M`.

For the cover, `kpLeviInduction` is by definition this Levi-in-Levi induction
for the closed subgroup `M̃_K`, the decomposition
`kpStandard_isSemidirectDecomposition_of_subset` and the closed radical `Ũ_I`.
Elements of `Ũ_I` have determinant one downstairs by
`det_projection_eq_one_of_mem_kpRadical`. One is an `n`-th power, so a
character trivial on the determinant-power preimage is trivial on `Ũ_I`. The
genuine twist `coveredLeviDeterminantPowerTwist` acts on the carrier of `τ`
by the restriction of `χ` to the covered Levi. After substituting the block
shape, `kpShapeLeviEquiv` is the identity. So its pullback has the same action
as the twist of the pulled-back representation by `χ` restricted to `M̃_I`.
This equality of representations on one carrier gives
`kpShapeLeviDeterminantPowerTwistIso`. Induction carries it to an isomorphism
of induced representations, and the previous criterion applies.

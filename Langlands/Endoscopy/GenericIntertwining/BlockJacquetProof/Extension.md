# Extension of the block Jacquet integral to a Whittaker functional

This module shows that at every parameter `s` the block Jacquet integral of
`Langlands.Endoscopy.GenericIntertwining.BlockModels.jacquetCell`, restricted to the
sections on which it converges absolutely, is the restriction of a Whittaker functional
on the whole parabolically induced representation `(standard F B).ind (leviAction F B π s)`.

Mathematically this is the standard remark accompanying AGIKMS §1.8 (and Jacquet's
treatment of the integral): the space of sections with absolutely convergent integral is
stable under right translation by the upper unipotent group `U`, the integral transforms by
the Whittaker character `χ` there, and a `(U, χ)`-equivariant functional on a
`U`-stable subspace of a smooth representation extends to the whole representation,
because `U` is exhausted by compact open subgroups and the Jacquet functor for
`(U, χ)` is exact.

## Declarations

- `isOpen_ker_entrywiseCharacter F ψ N`: the kernel of the standard Whittaker character
  `entrywiseCharacter ψ N` on `upperUnipotent N F` is open. For `N = 0` the group is
  trivial; otherwise the character is the Library's `standardCharacter`, which is
  continuous.
- `cellIntegrand F B π μ ψ ω s f`: an abbreviation for the integrand
  `n ↦ ω(f(w⁻¹ n)) χ(n)⁻¹` of `jacquetCell F B μ` at the section `f` of
  `(standard F B).sections (leviAction F B π s)`, where `w = long F B`.
- `cellIntegrand_add`, `cellIntegrand_smul`, `cellIntegrand_zero`: the integrand is linear
  in the section.
- `integrableSections F B π μ ψ ω s`: the submodule of sections whose integrand is
  integrable for the cell measure `(jacquetCell F B μ).μ`.
- `cellIntegral F B π μ ψ ω s`: the integral as a linear map on `integrableSections`.
- `exists_jacquetFunctional F B π μ ψ s hω`: if `ω` is a Whittaker functional on the block
  tensor for the Levi upper unipotent group and the character `leviWhittakerCharacter B ψ`
  (at parameter `0`), then there is
  `J ∈ functionals (upperUnipotent N F) (entrywiseCharacter ψ N) ((standard F B).ind (leviAction F B π s))`
  with `J f = ∫ cellIntegrand … f` for every section `f` whose integrand is integrable.

## Proof of `exists_jacquetFunctional`

Stability of `integrableSections` under right translation by `u ∈ U`, and the
transformation law `J'(u · f) = χ(u) J'(f)` of `cellIntegral`, are both
`hasIntegral_ind` from the module `BlockJacquetProof.Integral`. The induced representation is
smooth (`Induction.smoothInduced_smooth`) and `χ` has open kernel
(`isOpen_ker_entrywiseCharacter`). The Library lemma
`Jacquet.Localization.apply_eq_zero_of_mem_relations`, applied with the compact open
exhaustion `RankinSelberg.TwoBlockDeformation.unipotentExhaustion F N` of `U`, shows that
`cellIntegral` vanishes on the intersection of `integrableSections` with the
`(U, χ)`-relations, and `Jacquet.Localization.exists_functional_extension` then extends it
to a functional in `functionals U χ`.

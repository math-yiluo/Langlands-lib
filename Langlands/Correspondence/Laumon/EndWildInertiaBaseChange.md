# Wild inertia under finite extension of the constants

Laumon (1987), (2.5.2)–(2.5.3), printed pp. 165–167, descends the tame
assertions along extensions of the constants. This file shows that
restriction from the end field over a finite extension of constants
maps wild inertia onto the original wild inertia.

## Statements

- `localWildInertia_map_completionRestriction`: the image of local wild
  inertia of the completion `LaurentSeries k` under
  `completionRestriction k` is `endWildInertia k`.
- `endWildInertia_normal`: `endWildInertia k` is a normal subgroup of
  `Gal(endGenericClosure k/endField k)`.
- `localWildInertia_map_laurentGaloisMap`: for a finite extension
  `k₁` of `k`, the restriction `laurentGaloisMap k k₁` maps local wild
  inertia of `LaurentSeries k₁` onto local wild inertia of
  `LaurentSeries k`.
- `endWildInertia_map_laurentEndGaloisRestrict`: the restriction
  `laurentEndGaloisRestrict k k₁` of the end fields maps
  `endWildInertia k₁` onto `endWildInertia k`.
- `EndWildInertiaBaseChangeStatement`: for finite fields `k ⊆ k₁` and
  any embedding `ι` of `endGenericClosure k` into
  `endGenericClosure k₁` compatible with `endFieldMap k k₁`, the
  restriction `galoisRestrictAlong (endFieldMap k k₁) ι hι` maps
  `endWildInertia k₁` onto `endWildInertia k`.
  `endWildInertiaBaseChange` proves it.

## Proof

The first statement combines the two inclusions
`mem_endWildInertia_completionRestriction` and
`mem_map_localWildInertia_of_mem_endWildInertia`. Since
`completionRestriction k` is surjective (`henselianCompletionGalois`),
the image of the normal subgroup local wild inertia is normal.

For the completions, `LaurentSeries k₁` is obtained from
`LaurentSeries k` by adjoining roots of unity
(`laurentSeries_adjoin_rootsOfUnity`), an unramified extension.
Restriction of scalars then preserves wild inertia
(`map_restrictScalarsHom_localWildInertia`), and the comparison
`laurentSepClosureEquiv` of separable closures transports it
(`map_localWildInertia_of_semilinear`).

The restriction of end fields is compatible with completion
(`laurentEndGaloisRestrict_completionRestriction`), so the third
statement and the first statement for `k` and for `k₁` give the
fourth.

For an arbitrary compatible embedding `ι`, restricting it to the
normal closure gives an element `e` of the Galois group with
`laurentEndClosureMap k k₁ ∘ e = ι`. The private lemma
`galoisRestrictAlong_eq_conj` shows that the restriction along `ι` is
the restriction along `laurentEndClosureMap k k₁` followed by
conjugation by `e⁻¹`. Since `endWildInertia k` is normal, conjugation
does not change the image.

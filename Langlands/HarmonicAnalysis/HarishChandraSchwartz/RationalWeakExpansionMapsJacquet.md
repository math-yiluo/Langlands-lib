# The ordinary Jacquet module of a standard parabolic in the dynamic model

The weak constant term of Waldspurger's Proposition V.1.1 is read on the ordinary normalized
Jacquet module of the induced representation along the standard parabolic `P' = M'U'`. This is
the coinvariant module along `U'(F)` with the action of `M'(F)` normalized by the inverse half
modulus (`Jacquet.normalizedActionOfModulus … (standardRadicalModulus …)`). The continued factors
of the proof are descended by normalized first adjointness to the localized normalized Jacquet
module `jacquetFunctor (decomposition θ) …` of the dynamic parabolic of a cocharacter `θ`. This
module identifies the two models when `θ = i ∘ ζ` (the cocharacter `G_m → T` of `ζ` followed by
the torus `i : T → G`) for a standard cocharacter `ζ`. The opposite
side is `standardOppositeJacquetEquivDynamic` (module `StandardOppositeJacquetComparison`). The
normalized Jacquet convention is that of Waldspurger, *La formule de Plancherel pour les groupes
p-adiques (d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), I.3 (printed p. 243).

## General lemma

`Langlands.Aubert.General.ordinaryNormalizedJacquetEquivOfEq`: let `H` be a locally compact
nonarchimedean group, `N = N'` closed subgroups and `M = M'` subgroups normalizing them. The
coinvariants of a smooth representation `ρ` along `N`, with the action of `M` twisted by the
inverse half modulus `HaarModulus.closedInverseHalfCharacter N … M …`, are equivalent to the
normalized Jacquet module `normalizedJacquetFunctor N' M' …` of `ρ`, pulled back along
`MulEquiv.subgroupCongr : M ≃* M'`. After substituting the two equalities this is the inverse of
`normalizedJacquetOrdinaryEquiv`. `ordinaryNormalizedJacquetEquivOfEq_mk` shows that it sends the
class `Jacquet.mk ρ N v` to `Jacquet.Localization.mk ρ N' 1 v`.

## The standard case

The setting is a connected reductive `G` over a nonarchimedean local field, a maximal split torus
`i`, a generic cocharacter `ν`, a set `J` of simple roots and a standard cocharacter `ζ` of `J`.
Write `θ = i ∘ ζ`, the cocharacter of `G` given in Lean by `CommGroupScheme.groupHom ζ ≫ i`.

- `standardUnipotentPoints_eq_radical`: `U_J(F)` is the radical `radical θ` of the dynamic
  parabolic of `θ`.
- `standardLeviPoints_eq_levi`: `M_J(F)` is the dynamic Levi `levi θ`.

  Both are the rational points of the equalities of subgroup functors in
  `standardLevi_eq_dynamic`.
- `standardOrdinaryJacquetEquivDynamic ρ`: for a smooth representation `ρ` of `G(F)`, the
  equivalence of `Jacquet.normalizedActionOfModulus ρ U_J(F) M_J(F) … (standardRadicalModulus …)`
  with `(jacquetFunctor (decomposition θ) (radical_isClosed θ)).obj ρ` pulled back to `M_J(F)`.
  It is the general lemma for these two equalities.
- `standardOrdinaryJacquetEquivDynamic_mk`: it sends the class of `v` along `U_J(F)` to the class
  of `v` along `radical θ`.

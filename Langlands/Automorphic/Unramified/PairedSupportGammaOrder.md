# Local gamma orders of paired presentations from supercuspidal supports

Let `X` and `Y` be paired cuspidal presentations over a number field `F`, of
ranks `r + 1` and `t + 1`. Let `χ` be a Hecke character of `F` and `v` a finite
place. Let `K` be a p-adic field identified with the completion at `v` by `α`.
Let `ρX` and `ρY` be the local components at `v` of the classes of `X` and `Y`
over `K` (`HasPadicLocalComponent`). Suppose they have supercuspidal supports
`sX` and `sY` consisting of unitarizable classes. Let `χK` be a quasi-character
of `K` of absolute value one that is the local component `χ_v` read through
`α`: `χK y = χ_v z` whenever `z = α y`.

The theorem `PairedCuspidalPresentation.localPairGammaOrder_support` states
that the order at `s = 0` of the local gamma factor at `v` of the pair setup
`X.pairSetup Y.dual`, with twisting character `χ`, is the number of pairs
`(x, y) ∈ sX × sY` with `x ⊗ (χK ∘ det) = y`, counted with multiplicity.

This is the local lemma of the support comparison, the analogue for
supercuspidal supports of the order computation for supercuspidal
components. Mathematically the local gamma factor is `γ(s, X_v ⊗ χ_v × Y_v^∨)`.
For unitary supports its order at zero counts the pairs of the supports of
`X_v ⊗ χ_v` and `Y_v` that agree (module `UnitarySupportPairGammaOrder`).

## Helpers

- `nonempty_localComponent_equiv_of_hasPadicLocalComponent`: if an
  irreducible `ρ` is attached to the class of a cuspidal realization `T`,
  then the pullback along `α` of the irreducible local component at `v` of
  any spectral presentation of `T` is equivalent to `ρ`. The attached
  presentation `Q` and the given one present equivalent realizations, so
  their irreducible local components are equivalent
  (`nonempty_localComponent_equiv_of_equivalence`).
- `nonempty_heckeDeterminantTwist_localComponent_equiv`: the pullback of the
  local component of the twist of a presentation by `χ ∘ det` is equivalent
  to the twist of `ρ` by `χK ∘ det`. The local component of the twist is the
  twist of the local component by the local determinant character
  `χ.finiteLocalDeterminant`
  (`heckeDeterminantTwistLocalComponentEquiv`,
  `heckeDeterminantTwistRepresentationEquiv`). The local determinant
  character is `χ_v ∘ det` (`finiteLocalDeterminant_eq_finiteComponent_det`).
  Pullback along `α` commutes with the determinant
  (`GeneralLinear.determinant_fieldEquiv`), so it becomes `χK ∘ det` over `K`.
- `AutomorphicTwistSetup.nonempty_secondLocalComponent_equiv`: in an
  automorphic twist setup, if the pullback of the local component of the
  presentation of `Td'` is equivalent to `ρ`, then the pullback of the local
  component of the presentation of `T'` is equivalent to the smooth
  contragredient of `ρ`. The local components of contragredient
  realizations are contragredient (`cuspidalContragredientLocalCompatibility`).
  Pullback commutes with the smooth dual
  (`CuspidalSupport.QuotientAssembly.smoothDualPullbackEquiv`).

## Proof of the main theorem

Let `D = X.pairSetup Y.dual`. Its first presentation is that of `X`, and the
presentation of `D.Td'` is that of `Y`. The supports give irreducibility of
`ρX` and `ρY`. By the helpers, the pullback of the local component of the
twisted first realization is equivalent to `ρX ⊗ (χK ∘ det)`. The pullback of
the local component of the second realization is equivalent to `ρY^∨`. By
`IsobaricData.isSupercuspidalSupport_twist` and
`IsobaricData.isSupercuspidalSupport_contragredient` these have supports
`sX ⊗ χK` and `sY^∨`, classwise. Both consist of unitarizable classes
(`isUnitarizable_supercuspidalTwist_iff`,
`isUnitarizable_supercuspidalDual_iff`).
`AutomorphicTwistSetup.meromorphicOrderAt_zero_eq_supportCount` (module
`SupportConstituentPairGamma`) gives the order as the number of pairs
`(x', y') ∈ (sX ⊗ χK) × sY^∨` with `x' = y'^∨`. Since the contragredient is an
involution on supports (`map_supercuspidalDual_map_supercuspidalDual`), this
is the stated count.

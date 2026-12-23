# Dual Weil columns under the pinned twist, untwisted case

The pair count in the proof of AGIKMS Proposition 4.1.3 uses that the pinned twist of
`GL_N(E)` sends the supercuspidal representation attached to an irreducible Weil class to
the representation attached to the dual class. In the module
`Langlands.Endoscopy.CoTempered.MixedWeilColumns` this is the hypothesis `hmatch` of
`GeometricColumn.weilColumns`. This module proves it when the row has no quadratic lift,
so that the coefficient involution `r.σ` is the identity and the duality on Weil classes
`r.weilDual` is `dualBasisEquiv`.

## Gelfand–Kazhdan for the pinned twist

`twist_equiv_smoothContragredient` states that for `N > 0` and an irreducible admissible
representation `ρ` of `GL_N(E)` (topology of `fieldData F E`), the pullback of `ρ` along
`Shimura.KottwitzDual.twist N E`, that is `g ↦ J (g⁻¹)ᵀ J⁻¹` with `J` the signed
antidiagonal matrix, is equivalent to the smooth contragredient of `ρ`.

The theorem of Gelfand and Kazhdan, in the form
`Langlands.Classification.TwoFactorCommutativity.gelfandKazhdan_inverseTranspose`, gives
the same for the pullback along the inverse transpose. The operator `ρ(J⁻¹)` intertwines
the two pullbacks, since `J⁻¹ (J h J⁻¹) = h J⁻¹`; the proof composes this intertwiner with
the Gelfand–Kazhdan equivalence.

## The dual geometric column

`GeometricColumn.dual` sends a geometric representative `B` of the Weil class `b` to its
algebraic dual, a geometric representative of `dualBasisEquiv b`. Continuity and
irreducibility pass to the dual (`isContinuous_dual_iff`, `isIrreducible_dual_iff`). The
trace condition holds because the character of a dual takes the value of the original
character at the inverse element (`Representation.char_dual`), and the chosen representative
of `dualBasisEquiv b` is equivalent to the dual of the chosen representative of `b`.

`GeometricColumn.datum_dual` computes the cuspidal datum of `B.dual`: it is the datum
`cuspidalDatumOf` of the class `continuousIrreducibleDualEquiv` of the Weil class of `B`,
in the same rank, since the dual has the same dimension (`rank_dual`).

## The untwisted match

`RowContext.matched_dual_of_lift_none` assumes `r.lift = none` and the dual compatibility
`SupercuspidalDualCompatibility` of the supercuspidal map `c₀`. For geometric columns `B` of
`b` and `C` of `dualBasisEquiv b` it proves `r.Matched (B.datum c₀) (C.datum c₀)`:

1. By `GeometricColumn.datum_eq` the datum of `C` equals that of `B.dual`, which by
   `datum_dual` and the dual compatibility (`supercuspidalDualCompatibility_iff`) has the
   same rank as the datum of `B` and class `supercuspidalDual` of its class.
2. `GeneralLinear.SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff` turns this
   equality of classes into an equivalence between the smooth contragredient of the
   representative of `B.datum c₀` and the representative of `C.datum c₀`.
3. Since `r.σ = 1` (`r.trivial`), `glTwist r.σ` is `Shimura.KottwitzDual.twist` pointwise
   (`BaseChange.entrywiseAut_one_apply`), and `twist_equiv_smoothContragredient` gives the
   remaining equivalence.

`RowContext.matched_weilDual_of_lift_none` restates this for columns of `r.weilDual b`,
which is `dualBasisEquiv b` when there is no lift.

The case of a quadratic lift, where `r.σ` is the nontrivial automorphism of `E/F` and
`r.weilDual` is the conjugate dual, is not treated in this module: it also needs the
compatibility of `c₀` with Galois conjugation.

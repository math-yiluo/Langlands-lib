# Twists, contragredients and unitarity of local supercuspidal supports

A local supercuspidal support over a p-adic field `K` is a multiset of labels
`⟨m, x⟩`, with `x` a supercuspidal class of `GL_{m+1}(K)`. This module records
how supports behave under determinant twists and smooth contragredients, and
what `IsUnitarySupport` says about the individual classes.

- `IsUnitarySupport.isUnitarizable`: every class occurring in a support that
  satisfies `IsUnitarySupport` is unitarizable. The lattice element of the
  support (`localSupportLattice`) has the multiplicity of the class as its
  coefficient, and this multiplicity is positive. `IsUnitarySupport` says
  that this element is the image of an element of the free lattice on the
  unitary classes. Its coefficients therefore vanish outside the unitary
  classes (`Finsupp.mapDomain_of_notMem_range`).
- `isUnitarizable_supercuspidalTwist_iff`: twisting by a quasi-character of
  absolute value one preserves and reflects unitarizability of a
  supercuspidal class (`SupercuspidalClass.isUnitarizable_twist_iff`).
- `isUnitarizable_supercuspidalDual_iff`: the contragredient preserves and
  reflects unitarizability. This applies
  `isUnitarizable_supercuspidalClassContragredient_iff` with the hermitian
  clause `Classification.unitaryAdmissibleHermitianClause`.
- `map_supercuspidalDual_map_supercuspidalDual`: replacing every class of a
  support by its contragredient twice gives the support back, since the
  contragredient of supercuspidal classes is an involution
  (`supercuspidalDual_involutive`).
- `isSupercuspidalSupport_twist`: if `ρ` has supercuspidal support `s`, then
  `ρ ⊗ (χ ∘ det)` has the support obtained by twisting every class of `s` by
  `χ`. This is `IsSupercuspidalSupport.characterTwist`, rewritten from
  support data to the labels through `supercuspidalSupportDatum`.
- `isSupercuspidalSupport_contragredient`: the smooth contragredient of `ρ`
  has the support obtained by replacing every class of `s` by its
  contragredient. This is
  `CuspidalProductContragredient.isSupercuspidalSupport_contragredient`,
  rewritten in the same way through `CuspidalProductContragredient.dualDatum`
  and `dualClass_def`.

Both support statements follow from properties of normalized parabolic
induction. Twisting by a character of the group commutes with induction
(Bernstein–Zelevinsky (1977), Proposition 1.9(f), printed p. 445). The
contragredient of an induced representation is induced from the
contragredient (Bernstein–Zelevinsky (1977), Proposition 2.3(d), printed
p. 446). So twisting a normalized product of supercuspidal representations
by `χ ∘ det` twists every factor. The contragredient of a normalized product
is the normalized product of the contragredients.

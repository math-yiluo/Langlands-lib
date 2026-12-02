# Proof of uniqueness of the Weil side of a weak association from weak-equivalence rigidity

`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedRepresentationUniquenessReduction`
proves `AssociatedRepresentationUniquenessReductionStatement.{u, uV, uW, uP, uQ}`
at five independent universe levels: from
`WeakEquivalenceRigidityStatement.{u, uV, uW}` it derives
`AssociatedRepresentationUniquenessStatement.{u, uV, uW, uP, uQ}`.

## The proof

Let `c` be an arithmetic class family, `E/F` a Galois extension of number
fields with `[CompactSpace (AdeleQuotient F)]`, `π` an actual cuspidal class of
`GL_{r+1}` over `F`, and `S`, `S'` semisimple representations of
`W_{E/F}` with `IsWeaklyAssociatedClass.{u, uV, uP} S π` and
`IsWeaklyAssociatedClass.{u, uW, uQ} S' π`.

1. Choose an actual cuspidal realization `T` with class `π`
   (`IsoClass.exists_representative`).
2. By `isWeaklyAssociatedClass_isoClass_iff`, the first association gives a
   cuspidal spectral presentation `P` of `T`, in universe `uP`, whose
   spectral system is weakly associated with `S`.
3. `IsWeaklyAssociatedClass.presentation`, from the module
   `Langlands.Automorphic.AssociatedPresentationSpectrum`, applied to the
   second association and to `P`, shows that `S'` is weakly associated with
   the same spectral system of `P`. This is the comparison of different
   presentations of one actual cuspidal realization: by
   `CuspidalSpectralPresentation.spectralSystem_sameEulerPolynomials`, the
   presentation in universe `uQ` witnessing the second association and `P`
   have equal Euler polynomials at every place outside both exceptional
   sets.
4. Two representations weakly associated with one spectral system are weakly
   equivalent (`IsWeaklyEquivalent.of_isWeaklyAssociated`).
5. Weak association includes continuity, so `S` and `S'` are continuous. They
   are semisimple by hypothesis and weakly equivalent by step 4, so the
   premise `WeakEquivalenceRigidityStatement`, applied to `c`, `F`, `E`, `S`
   and `S'`, gives `Nonempty (FiniteRepresentation.Equiv S S')`.

## Source

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un
corps p-adique*, Invent. Math. 139 (2000), 439–455,
`henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
Section 2.2, printed p. 444 (PDF p. 6). The proof follows the derivation
described in item 7 of the page of
`Langlands.Automorphic.AssociatedUniquenessStatement`: the rigidity applies
to two representations associated with one cuspidal class once the
presentations witnessing the two associations are compared.

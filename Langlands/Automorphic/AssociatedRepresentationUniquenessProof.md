# Uniqueness of the Weil side of a weak association with a cuspidal class

The module `Langlands.Automorphic.AssociatedRepresentationUniquenessProof` proves the
proposition
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedRepresentationUniquenessStatement.{u, uV, uW, uP, uQ}`
(module `Langlands.Automorphic.AssociatedUniquenessStatement`) as the theorem
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedRepresentationUniqueness`,
at five arbitrary independent universes and with no hypotheses. The only axioms used are
`propext`, `Classical.choice` and `Quot.sound`.

## The statement

Let `c` be a class family with `IsArithmeticClassFamily c`, `E/F` a finite Galois extension
of number fields with `[CompactSpace (AdeleQuotient F)]`, and `π` an actual cuspidal class of
`GL_{r+1}` over `F`. If two semisimple finite-dimensional complex representations `S`
(universe `uV`) and `S'` (universe `uW`) of the relative Weil group
`W_{E/F} = RelativeWeilGroup c F E` are both weakly associated with `π`
(`IsWeaklyAssociatedClass`, with witnessing presentations in universes `uP` and `uQ`), then
`S` and `S'` are equivalent: `Nonempty (FiniteRepresentation.Equiv S S')`. This is the
uniqueness of the Weil side in Henniart (2000), §2.2.

## The proof

The proof is the single term

```lean
associatedRepresentationUniquenessReduction weakEquivalenceRigidity
```

It combines two theorems of the namespace
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup`:

1. `weakEquivalenceRigidity` (module `Langlands.Automorphic.WeakEquivalenceRigidityProof`)
   proves `WeakEquivalenceRigidityStatement.{u, uV, uW}`: two continuous semisimple
   representations of `W_{E/F}`, for an arithmetic class family, that are weakly equivalent
   (`IsWeaklyEquivalent`: at almost every finite place of `F` both are unramified and match
   one common Euler polynomial) are equivalent. Its proof shows that the two characters
   agree at every element of `W_{E/F}` and concludes by the Brauer–Nesbitt theorem for
   semisimple representations in characteristic zero
   (`Langlands.GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq`). The
   equality of characters uses the independence of Hecke characters in
   `eq_zero_of_mem_continuousCharacterSpan` (module
   `Langlands.ClassFieldTheory.Global.RelativeWeilCharacterIndependence`), which applies the rank-one Hecke power-trace
   independence `Langlands.Automorphic.Unramified.heckePowerTraceIndependence`; that theorem
   is the rank-one case of `Langlands.Automorphic.Unramified.cuspidalSpectralRigidity`,
   proved from absolute convergence of cuspidal pair Euler products and the pole profile of
   completed cuspidal pair L-functions.
2. `associatedRepresentationUniquenessReduction` (module
   `Langlands.Automorphic.AssociatedRepresentationUniquenessReductionProof`) proves
   `AssociatedRepresentationUniquenessReductionStatement.{u, uV, uW, uP, uQ}`, the
   implication from `WeakEquivalenceRigidityStatement.{u, uV, uW}` to
   `AssociatedRepresentationUniquenessStatement.{u, uV, uW, uP, uQ}`. Given the two
   associations, it chooses a cuspidal realization `T` of `π`, takes a presentation of `T`
   witnessing the first association (`isWeaklyAssociatedClass_isoClass_iff`), transports the
   second association to that presentation (`IsWeaklyAssociatedClass.presentation`), so that
   `S` and `S'` are weakly associated with one spectral system and hence weakly equivalent
   (`IsWeaklyEquivalent.of_isWeaklyAssociated`); weak association includes continuity, so the
   rigidity applies.

Applying the second theorem to the first gives the statement. Lean infers the universe
levels of `weakEquivalenceRigidity` from those of the reduction, so the theorem holds at
every choice of `u`, `uV`, `uW`, `uP`, `uQ`.

## Source

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
p-adique*, Invent. Math. 139 (2000), 439–455, `henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`, §2.2, printed p. 444.
Henniart states, for the absolute Weil group `W_F`, that an automorphic representation is
associated with at most one continuous semisimple representation of degree `n`, as a variant
of the Chebotarev density theorem following from arguments on L-functions. The Library
statement is the relative form for `W_{E/F}` described on the page of
`Langlands.Automorphic.AssociatedUniquenessStatement`. The proof applies
`associatedRepresentationUniquenessReduction` to compare the two cuspidal presentations and
uses `weakEquivalenceRigidity` to compare characters. The latter uses rank-one Hecke
power-trace independence, obtained from `cuspidalSpectralRigidity` using absolute convergence
of pair Euler products and the pole profile of completed pair L-functions.

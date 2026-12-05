# Witnessed cyclic comparison from the support comparison for unitary supports

The module `Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonUnitarySupportTC`
proves one public theorem,
`Langlands.VirtualRepresentation.RelativeGlobal.exists_witnessedGenerators_cyclicComparisonTC_of_unitarySupport`.

## Statement

The theorem has the hypotheses and the conclusion of
`exists_witnessedGenerators_cyclicComparisonTC` (module
`Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonTC`), with two changes. In
place of `Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP}` it
assumes `IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}`
(module `Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonStatement`).
It also assumes `IsWeakCyclicBaseChange S Ch`, because that statement requires it of the
local map.

The setting: number fields `F ⊆ E ⊆ L` with `F` and `E` totally complex, `L/F` Galois and
`E/F` cyclic of the degree of a cyclic prime step `S` of p-adic fields, a weak cyclic
base change `Ch` of `S` (`IsWeakCyclicBaseChange S Ch`) certified by σ-lifts for every
`σ ≠ 1`, a finite place `v` of `F` with a unique place `w`
of `E` above it, a place `t` of `L` above `w` with a local relative Weil map, and
completion isomorphisms `αF`, `αE` with the two ends of `S` that commute with the
embedding. Take an irreducible unitary representation `A` of the relative Weil group
`W_{L/F}` weakly associated with a cuspidal class `π`, and a family `B` of irreducible
unitary representations of `W_{L/E}`, each weakly associated with the corresponding
member of a family `πE` of cuspidal classes over `E`. Assume that the direct sum of `B`
is isomorphic to the restriction of `A`, and that `πE`, as isobaric datum, is unitary and
a weak base change of `π`. The theorem gives a lower witnessed generator `dF` at `v` and
upper witnessed generators `dE` at `w` such that:

- the exact realization of the Weil element of `dF` is the local exact class of `A` at `v`;
- restriction along `S.embedding` sends the transported Weil element of `dF` to the sum of
  the transported Weil elements of the `dE i`;
- `cyclicBaseChangeLatticeMap S Ch` sends the transported automorphic element of `dF`
  to the sum of the transported automorphic elements of the `dE i`.

## Proof

The proof is that of `exists_witnessedGenerators_cyclicComparisonTC` up to the last
clause. The lower generator and its attached local support `sF` come from
`exists_witnessedGenerator_localSupportTC`; the upper generators come from the same
theorem at `w`, and `IsobaricData.exists_localSupport_of_family` assembles their supports
into an attached support `s` of the isobaric datum of `πE`. The lattice element of `sF`
is the image under `PadicSupercuspidal.includeUnitary` of the transported automorphic
element of `dF`, and that of `s` is the sum of such images; moving the sum inside
`includeUnitary` by `map_sum` shows that it is itself an image. Both supports therefore
satisfy `IsobaricData.IsUnitarySupport`. Every infinite place of `E` is unramified over
the totally complex field `F`, because it lies over a complex place
(`NumberField.InfinitePlace.isUnramified_iff`); a private lemma of the module gives the
instance `IsUnramifiedAtInfinitePlaces F E`. The unitarity of the lower isobaric datum
comes from the unitary central character of the associated class, as in the original
theorem. The support comparison for unitary supports, applied to these data, gives the
last clause.

The module also contains a private copy of the lemma that transports the exact
realization of a unitary Weil lattice element along the completion isomorphism, which
is private in `Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonTC`.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies 120 (1989): Chapter III, Theorem 5.1,
  printed pp. 212–213 (`arthur-clozel-1989-base-change`).
- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455 (`henniart-2000-simple-proof`):
  Théorème 2.4, printed p. 445.

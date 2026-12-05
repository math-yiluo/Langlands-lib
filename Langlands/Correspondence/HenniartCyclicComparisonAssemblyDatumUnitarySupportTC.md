# The comparison submodule on a monomial generator, from unitary support comparison

The module `Langlands.Correspondence.HenniartCyclicComparisonAssemblyDatumUnitarySupportTC`
proves one public theorem,
`Langlands.Henniart.Numerical.exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer_of_unitarySupport`.

## Statement

The theorem has the hypotheses and the conclusion of
`exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer` (module
`Langlands.Correspondence.HenniartCyclicComparisonAssemblyDatumTC`, whose page describes
them), with two changes. In place of
`Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP}` it assumes
`IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}`
(module `Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonStatement`).
It also assumes that the local map `Ch` is a weak cyclic base change of `S`
(`IsWeakCyclicBaseChange S Ch`), which it passes on to the witnessed generators.

In short: for CM number fields `F`, `E`, `D` inside a finite Galois field `L` over `F`,
with `E/F` cyclic of the degree of a prime cyclic step `S`, a relatively regular,
conjugate-inverse Hecke character `ξ` of `D` with a weak cuspidal automorphic induction
`π` to `F`, and the conclusion of the monomial cyclic transfer for this `ξ` and `π` as a
hypothesis, the theorem gives a member of `candidatePairCompatibleSubmodule S Ch ΦF ΦE`
whose exact realization over `S.base` is the transported corrected local class at `v`:
the induction from `W_{D_u}` of the reciprocity character of the local component of `ξ`
at the unique place `u` above `v`, twisted by an unramified character of modulus one.
Here `ΦF` and `ΦE` are the transported composite maps of Henniart (2000), 3.8, assumed to
satisfy `LatticeMap.OperationProperties`.

## Proof

The proof is that of `exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer`, with
the witnessed generators supplied by
`Langlands.VirtualRepresentation.RelativeGlobal.exists_witnessedGenerators_cyclicComparisonTC_of_unitarySupport`
(module `Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonUnitarySupportTC`)
in place of `exists_witnessedGenerators_cyclicComparisonTC`. That theorem gives a lower
witnessed generator and upper witnessed generators whose Weil elements and base-changed
automorphic elements correspond. The generated isometries send each witnessed Weil element
to its automorphic element, so the transported lower element lies in the comparison
submodule; the exact local induction formula identifies its realization with the induced
class at `u`; the comparison submodule is stable under modulus-one unramified twisting,
which gives the corrected class.

The module contains private copies of two lemmas that are private in
`Langlands.Correspondence.HenniartCyclicComparisonAssemblyDatumTC`: the transport of an
unramified character along the completion isomorphism, and the value of a transported
composite map on a witnessed Weil element.

## Sources

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455 (`henniart-2000-simple-proof`):
  §§3.4, 3.7 and 3.8, printed pp. 449–451.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies 120 (1989): Chapter III, Theorem 5.1,
  printed pp. 212–213 (`arthur-clozel-1989-base-change`).

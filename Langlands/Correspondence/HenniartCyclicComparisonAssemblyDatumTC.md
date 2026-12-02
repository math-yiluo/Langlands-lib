# The comparison submodule on a monomial generator, from a given transfer

The module `Langlands.Correspondence.HenniartCyclicComparisonAssemblyDatumTC`
proves one public theorem,
`Langlands.Henniart.Numerical.exists_candidatePairCompatibleSubmodule_inducedTC_of_transfer`.

## Statement

The setting is that of the theorem
`exists_candidatePairCompatibleSubmodule_inducedTC` of the module
`Langlands.Correspondence.HenniartCyclicComparisonAssemblyTC`: CM number fields
`F`, `E`, `D` inside a finite Galois field `L` over `F`, with `E/F` cyclic of
degree that of a prime cyclic step `S` of p-adic fields; a place `v` of `F`
with a unique place `w` of `E` above it, a place `t` of `L` above `w`, a local
relative Weil map at `t`, completion isomorphisms `αF`, `αE` with the two ends
of `S` compatible with the embedding, and the generated positive isometries
`TF`, `TE` of the two relative Weil images. The lattice maps `ΦF` and `ΦE` are
the transported composite maps `henniartCompositeMap` of Henniart (2000), 3.8,
at the two ends.

For a relatively regular, conjugate-inverse Hecke character `ξ` of `D`, a
weak cuspidal automorphic induction `π` of `ξ` to `F`, a place `u` of `D`
that is the only one above `v`, a geometric reciprocity candidate `eu` at `u`
and a modulus-one scalar `z`, the theorem takes as a hypothesis `htransfer`
the conclusion of the monomial cyclic transfer for this `ξ` and `π`: families
`πE` and `A` on `Fin k`, each `A i` an irreducible unitary representation of
`W_{L/E}` weakly associated with `πE i`, the direct sum of the `A i`
equivariantly isomorphic to the restriction to `W_{L/E}` of the induced
reciprocity representation of `ξ`, and `Finset.univ.val.map πE` unitary
isobaric data that is a weak base change of `π`. The isomorphism clause is
read with the relative Galois topologies of `L/F` and `L/E`, as in
`Langlands.Global.HenniartMonomialCyclicTransferStatement`.

If `ΦF` and `ΦE` satisfy `LatticeMap.OperationProperties`, the theorem gives a
member `x` of `candidatePairCompatibleSubmodule S Ch ΦF ΦE` whose exact
realization over `S.base` is the transport along `αF` of the corrected local
class at `v`: the induction from `W_{D_u}` of the reciprocity character of
the local component of `ξ` at `u`, twisted by the unramified character of `z`.

The difference from `exists_candidatePairCompatibleSubmodule_inducedTC` is
that the transfer is a hypothesis on the one character `ξ`, not the
proposition `HenniartMonomialCyclicTransferStatement` for all characters. A
caller can therefore obtain it from a transfer that requires further data on
`ξ`, such as
`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerStatement`,
which assumes the exact-stabilizer datum of Harris (1998), Proposition 4.8,
with even real degree and weights at distance at least two.

## Proof

The proof is that of `exists_candidatePairCompatibleSubmodule_inducedTC`, with
`htransfer` in place of the application of the transfer proposition. The
induced reciprocity representation of `ξ` is irreducible by relative
regularity, unitary by conjugate inversion, and weakly associated with `π`
(`weakInductionAssociation_of_local`). With the enumeration `htransfer`, the
witnessed-generator comparison `exists_witnessedGenerators_cyclicComparisonTC`
gives a lower witnessed generator and upper witnessed generators whose Weil
elements and base-changed automorphic supports correspond. The generated
isometries send each witnessed Weil element to its automorphic element, so the
transported lower element lies in the comparison submodule. The exact local
induction formula identifies its realization with the induced class at `u`.
The comparison submodule is stable under modulus-one unramified twisting, and
the completion isomorphism preserves the local degree; this gives the
corrected class.

The module contains private copies of two lemmas that are private in
`Langlands.Correspondence.HenniartCyclicComparisonAssemblyTC`: the transport of
an unramified character along the completion isomorphism, and the value of a
transported composite map on a witnessed Weil element.

## Sources

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), 439–455
  (`henniart-2000-simple-proof`): §§3.4, 3.7 and 3.8, printed pp. 449–451.
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), 177–210 (`harris-1998-local-langlands`):
  Proposition 4.8, printed p. 201.

# Cyclic base change comparison for unitary local supports from the cuspidal lift

This file proves `Langlands.Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonFromLiftStatement` (in `Langlands/Automorphic/Unramified/CyclicBaseChangeUnitarySupportComparisonReductionStatement.lean`) as the theorem `cyclicBaseChangeUnitarySupportComparison_of_cuspidalLift`. The statement is the implication that derives `CyclicBaseChangeUnitarySupportComparisonStatement` from two hypotheses: the cuspidal cyclic lift with two split supercuspidal places (`TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement`), and the comparison of local supports of two weak base changes (`Unramified.IsobaricWeakBaseChangeLocalSupportStatement`).

The file does not prove either hypothesis.

## Universe parameters

`CyclicBaseChangeUnitarySupportComparisonFromLiftStatement.{uK, uV, uP}` unfolds to

`CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0} → IsobaricWeakBaseChangeLocalSupportStatement.{uK, uV, 0, 0, uP, uP} → CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}`.

In the conclusion the number fields `F` and `E` lie in `Type`, the p-adic fields in universe `uK`, the representation spaces of the supercuspidal classes in universe `uV`, and the presentations of both isobaric data in the same universe `uP`. The cuspidal lift is used with fields in `Type` and with lower and upper presentations at universe `0`. The resulting classes are compared at universe `uP` through universe lifts of the presentations. The support comparison is used at the universes of the conclusion.

## What is used of the cuspidal lift

The cuspidal lift enters only through `Unramified.exists_referencePair` (in `Langlands/Automorphic/Unramified/CyclicReferencePair.lean`). It is applied to cuspidal classes chosen by the proof, in prime degree `[E : F] = S.degree`. These classes have unitary central character and are supercuspidal at two split places and at `v`. The proof uses existence of the lift together with clauses 1, 2, 5 and 6:

- clause 1: unitary central character of the lift;
- clause 2: arithmetic weak base change;
- clause 5: the σ-lift at the place `v`, which has a single place `w` above it;
- clause 6: irreducibility and admissibility of the component at `w`.

Clauses 3 and 4 are not used.

## Proof from the cuspidal lift

Let the data be as in the statement: a weak cyclic base change `Ch` of `S` certified by σ-lifts; a cyclic extension `E/F` unramified at the infinite places, of degree `S.degree`; unitary isobaric data `DE` weakly lifting `DF`; a place `v` with unique place `w` above it; identifications `αF`, `αE`; and unitary supports `sF` of `DF` at `v` and `sE` of `DE` at `w`.

1. Write `sF` as a list `l`. By `isUnitarySupport_iff` (in `Langlands/Correspondence/WeakCyclicBaseChangeSupportUnitarity.lean`) every class of `sF` is unitary.
2. For each position `j` of `l`, with entry `⟨k, π⟩`, `exists_referencePair` gives the following:
   - unitarizable cuspidal classes `T j` over `F` and `U j` over `E`, with `U j` a weak base change of `T j`;
   - local components `ρF j` of `T j` at `v` with supercuspidal support `{⟨k, π⟩}`;
   - local components `ρE j` of `U j` at `w` with supercuspidal support `Ch k π`, all of whose classes are unitary.
3. Let `B` be the isobaric datum `∑ⱼ T j` over `F` and `D` the datum `∑ⱼ U j` over `E`. Both are unitary. `D` is a weak base change of `B` by `isWeakBaseChangeOf_map`, which combines `isWeakBaseChangeOf_ofCuspidal_iff`, `IsWeakBaseChangeOf.add` and `isWeakBaseChangeOf_zero`. By the definition of `HasLocalSupercuspidalSupport`, `B` has local support `∑ⱼ {l[j]} = sF` at `v` and `D` has local support `∑ⱼ Ch l[j]` at `w`. The latter support is unitary by step 2 and `isUnitarySupport_iff`.
4. `IsobaricWeakBaseChangeLocalSupportStatement` applied to `A = DF`, `B`, `C = DE`, `D` with `sA = sB = sF` gives `sE = ∑ⱼ Ch l[j]`.
5. `localSupportLattice_bind` gives `cyclicBaseChangeLatticeMap S Ch (localSupportLattice sF) = localSupportLattice (sF.bind Ch)`. `coe_bind_eq_sum_getElem` identifies `sF.bind Ch` with `∑ⱼ Ch l[j]`, which is `sE` by step 4.

In short, the lower support is realized by a sum of cuspidal reference classes, each reference class is lifted by cyclic base change, and the support comparison transfers the equality of the lower supports to the upper supports.

## Auxiliary lemmas

- `coe_bind_eq_sum_getElem`: for a list `l` and `f : α → Multiset β`, the bind of `l` along `f` is `∑ j : Fin l.length, f l[j]` (`Fin.sum_univ_fun_getElem`).
- `isWeakBaseChangeOf_map`: if `ofCuspidal (a' i)` is a weak base change of `ofCuspidal (a i)` for every `i` in a multiset `s`, then `s.map a'` is a weak base change of `s.map a`. The proof is by induction on `s`, using `isWeakBaseChangeOf_zero` and `IsWeakBaseChangeOf.add`.

# Local lattice comparison for unitary supports of cyclically related isobaric data

```lean
Langlands.Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, uF, uE, uP, uQ} : Prop
```

This `def` is a proposition. It is clause N′ of
`Unramified.CyclicStrongBaseChangeSupportStatement`, in the lattice form of
`CyclicBaseChangeLocalSupportComparisonStatement`, for local supports all of
whose classes are unitary and for extensions unramified at the infinite places.
This file states it and does not prove it.

## Hypotheses

The binders are those of `CyclicBaseChangeLocalSupportComparisonStatement`
(see its page for the local and global data), with four changes:

- the antecedent `Unramified.CyclicStrongBaseChangeSupportStatement →` is
  absent;
- the hypothesis `IsWeakCyclicBaseChange S Ch` (namespace
  `Langlands.Henniart.Numerical`, module
  `Langlands.Correspondence.HenniartCyclicBaseChange`) precedes the
  certification of `Ch` by σ-lifts;
- the instance `[IsUnramifiedAtInfinitePlaces F E]` (Mathlib: every infinite
  place of `E` is unramified over `F`) follows `[IsCyclic (E ≃ₐ[F] E)]`;
- after the two support relations
  `DF.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hpF S.base αF sF` and
  `DE.HasLocalSupercuspidalSupport.{uE, uQ, uK, uV} w.1 hpE S.top αE sE`
  come `IsUnitarySupport S.base sF` and `IsUnitarySupport S.top sE` (module
  `Langlands.Automorphic.IsobaricUnitarySupport`): the lattice elements of
  both supports are images of `PadicSupercuspidal.includeUnitary`, that is,
  every class occurring in `sF` or `sE` is unitarizable.

So: `p` is a prime, `S : CyclicPrimeStep.{uK} p` a cyclic extension of prime
degree of p-adic fields, `Ch : CyclicBaseChangeMap.{uK, uV} S` a weak cyclic
base change (clauses (W1)–(W4) of `IsWeakCyclicBaseChange`) certified by `BaseChange.IsSigmaLiftOnSupercuspidals S.embedding Ch σ` for
every `σ ≠ 1`; `E/F` is a cyclic extension of number fields with compact adele
quotients, unramified at the infinite places, with
`Module.finrank F E = S.degree`; `DF` and `DE` are unitary isobaric data with
`IsWeakBaseChangeOf.{uF, uE, uP, uQ} DE DF`; `v` is a finite place of `F` with a
unique place `w` above it; `αF` and `αE` identify `S.base` and `S.top` with the
completions at `v` and `w` and commute with `S.embedding` and
`FiniteExtension.completionMap v w.1`.

## Conclusion

```lean
cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base sF) =
  localSupportLattice S.top sE
```

Mathematically the left side is the lattice element of
`sF.bind (fun x => Ch x.1 x.2)`, so the conclusion says that `sE` is that
multiset (see the page of `CyclicBaseChangeLocalSupportComparisonStatement`).

## Relation to the strong statement

The statement follows in one line from
`Unramified.CyclicStrongBaseChangeSupportStatement` at the same universe
parameters: drop the hypothesis `IsWeakCyclicBaseChange S Ch`, the instance
`IsUnramifiedAtInfinitePlaces F E` and the two `IsUnitarySupport` hypotheses,
and apply the theorem
`cyclicBaseChangeLatticeMap_localSupport` (module
`Langlands.Automorphic.Unramified.CyclicBaseChangeLocalSupportComparison`),
which proves `CyclicBaseChangeLocalSupportComparisonStatement`. The strong
statement is the support form of Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter III, Theorem 5.1,
printed pp. 212–213, which rests on the comparison of the discrete parts of two
trace formulas. The present statement asks for less, and for supports of
unitary classes it can be derived without that comparison:

1. for each occurrence `⟨k, ρ⟩` of `sF`, a cuspidal class over `F` with
   component `ρ` at `v` (transported by `αF`) and two supercuspidal places
   split in `E`, and its cuspidal cyclic lift over `E`
   (`CuspidalCyclicBaseChangeLiftAnyDegreeStatement`), whose component at `w`
   is a σ-lift of `ρ`, hence has support `Ch k ρ` by the uniqueness of σ-lifts;
2. the isobaric sums of these classes and of their lifts form a weak base
   change pair with supports `sF` at `v` and `sF.bind (fun x => Ch x.1 x.2)` at
   `w`; all classes of the latter are unitary (see below), and
   `IsobaricWeakBaseChangeLocalSupportStatement` (module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportStatement`),
   applied to this pair and to `DF`, `DE`, identifies `sE` with that multiset.

This derivation is described, not checked here.

## The hypotheses added

**Unitary supports.** The comparison of supports in step 2 counts coincidences
of classes by orders at `s = 0` of gamma factors of pairs. For unitary
supercuspidal classes `x` and `y`, the order of `γ(s, x × y∨, ψ)` at `s = 0` is
`1` if `x ≅ y` and `0` otherwise, since the reflected factor
`L(1 − s, x∨ × y)` has no pole there. For classes `ρ ν^a` and `ρ ν^b`, with
`ν = |det|` and real exponents, the reflected factor has a pole at `s = 0` when
`a − b = 1`. Outside unitary supports the count therefore needs control of the
differences of the exponents (see the page of
`IsobaricWeakBaseChangeLocalSupportStatement`). Where the Library applies clause N′, in
`exists_witnessedGenerators_cyclicComparisonTC` (module
`Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonTC`), the lattice
elements of both supports are given as values of
`PadicSupercuspidal.includeUnitary`, so both `IsUnitarySupport` hypotheses are
available there.

**Infinite places.** `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` asks that
every infinite place be cyclic-shift split. The theorem
`unramifiedInfiniteCyclicSplit` (module
`Langlands.TraceFormula.UnramifiedInfiniteCyclicSplit`) proves
`UnramifiedInfiniteCyclicSplitStatement`, which derives this from
`IsUnramifiedAtInfinitePlaces` for fields in one universe. When `F` is totally
complex, every infinite place of `E` is complex over a complex place and so
unramified; the instance is then obtained from
`NumberField.InfinitePlace.isUnramified_iff` and
`NumberField.IsTotallyComplex.isComplex`.

**Weak cyclic base change.** Step 2 applies
`IsobaricWeakBaseChangeLocalSupportStatement`, which asks that all four
supports consist of unitary classes, so the classes of `Ch k ρ` must be unitary
for each unitary `ρ` in `sF`. Clauses (W3a) and (W3b) of
`IsWeakCyclicBaseChange S Ch` make `Ch k ρ` either a single class or the
Galois orbit `S.galoisOrbit τ₁` of one class `τ₁`; in both cases all its
classes have central characters of the same absolute value. The σ-lift of `ρ`
is the component at `w` of a cuspidal representation with unitary central
character, and that central character is the product of the central characters
of the classes of `Ch k ρ` (each restricted to the scalars of its rank), so each
of these classes has a unitary central character. A supercuspidal
representation with a unitary central character is unitarizable
(`supercuspidalUnitaryCentralCharacterUnitarizable`, Renard VI.2.1 and IV.3.2).
In the Library the same hypothesis occurs together with the σ-lift
certification of `Ch` in
`Henniart.CandidateFiniteImageBaseChangeCompatibilityReductionStatement`
(module
`Langlands.Correspondence.HenniartCandidateBaseChangeFiniteImageReductionStatement`).

## Universes

The order is that of `CyclicBaseChangeLocalSupportComparisonStatement` and of
`Unramified.CyclicStrongBaseChangeSupportStatement`: `uK` for the local fields,
`uV` for the genuine supercuspidal classes, `uF` and `uE` for the number fields
`F` and `E`, and `uP` and `uQ` for the spectral presentations over `F` and `E`.

# Local lattice comparison for cyclically related isobaric data

```lean
Langlands.Automorphic.IsobaricData.CyclicBaseChangeLocalSupportComparisonStatement.{uK, uV, uF, uE, uP, uQ} : Prop
```

This `def` is a conditional proposition: its hypothesis is the whole
four-clause conjunction
`Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, uF, uE, uP, uQ}`,
with the universe parameters in the same order. The setting of the
conclusion is that of clause N′ of that statement (nonsplit finite places).
This file states the implication and does not prove it.

## Local data

- `p` is a prime with `[Fact p.Prime]` and `S : CyclicPrimeStep.{uK} p` is a
  cyclic extension of prime degree of p-adic fields: the top field `S.top`
  is an extension of the base field `S.base` through the `ℚ_p`-algebra map
  `S.embedding`, Galois for the induced algebra structure, with Galois group
  `S.Gal` of prime order and degree `S.degree`.
- `Ch : CyclicBaseChangeMap.{uK, uV} S` sends an index `k` and a genuine
  supercuspidal class of `GL_{k+1}(S.base)` to a multiset of successor-rank
  labels of supercuspidal classes over `S.top`, of possibly different ranks.
- For every `σ : S.Gal` with `σ ≠ 1`, the published certification
  `BaseChange.IsSigmaLiftOnSupercuspidals S.embedding Ch σ` holds: every
  actual supercuspidal representative of a class `π` of rank `k + 1` has a
  σ-lift, in the sense of Henniart–Lemaire (2011), II.2.7, to an admissible
  representation of `GL_{k+1}(S.top)` with a σ-intertwiner, and `Ch k π`,
  read as cuspidal data by `supercuspidalSupportDatum`, is a supercuspidal
  support of that lift.

## Global data

- `F : Type uF` and `E : Type uE` are number fields, `E` is an `F`-algebra
  with `[IsGalois F E]` and `[IsCyclic (E ≃ₐ[F] E)]`, the quotients
  `AdeleQuotient F` and `AdeleQuotient E` are assumed compact (as in the
  strong statement), and `Module.finrank F E = S.degree`.
- `DF : IsobaricData F` and `DE : IsobaricData E` are both unitary
  (`IsUnitary`), and `IsWeakBaseChangeOf.{uF, uE, uP, uQ} DE DF` holds, with
  the upper datum first: equal ranks and arithmetic weak base change between
  attached spectral systems.
- `v : FinitePlace F` and `w : FinitePlacesAbove E v`, and every place of `E`
  above `v` equals `w`.
- `hpF : residuePrime v = p` and `hpE : residuePrime w.1 = p`.
- `αF` and `αE` are `ℚ_p`-algebra equivalences from `S.base` and `S.top` to
  the completions `padicFieldAt v hpF` and `padicFieldAt w.1 hpE`; the `letI`
  in each type installs the canonical `ℚ_p`-algebra structure of the
  completion, as in `HasLocalSupercuspidalSupport`.
- The square commutes pointwise:
  `αE (S.embedding x) = FiniteExtension.completionMap v w.1 (αF x)` for every
  `x : S.base.Carrier`.
- `sF` and `sE` are arbitrary multisets of successor-rank labels over
  `S.base` and `S.top` with
  `DF.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hpF S.base αF sF` and
  `DE.HasLocalSupercuspidalSupport.{uE, uQ, uK, uV} w.1 hpE S.top αE sE`.
  The relation enumerates all global constituents with multiplicity, attaches
  an actual local component to each through the given field identification,
  and adds their supercuspidal supports. Neither support is a chosen value;
  the statement does not assert that a support exists.

## Conclusion

```lean
cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base sF) =
  localSupportLattice S.top sE
```

`localSupportLattice` (module `Langlands.Automorphic.IsobaricSupportLattice`)
sends a support multiset to the sum of the basis elements of its occurrences
in the free integral supercuspidal lattice, and
`Henniart.Numerical.cyclicBaseChangeLatticeMap S Ch` is the `ℤ`-linear
extension sending the basis element of a class `π` of rank `k + 1` to the sum
of the basis elements of the occurrences of `Ch k π`. Mathematically, the
left side is therefore the lattice element of
`sF.bind (fun x => Ch x.1 x.2)`. Since the coefficients of a lattice element
of a support are the multiplicities of its labels, the conclusion says that
`sE` is this multiset, with all occurrence multiplicities. These two
identifications are explanations; this file proves neither.

## Derivation and sources

The statement is derived, not transcribed. Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), source
`arthur-clozel-1989-base-change`, Chapter III, Definition 1.2, printed p. 199
(PDF p. 213), calls `Π` a strong base change lift of `π` when for every
place `w | v` the component `Π_w` is a base change lift of `π_v`. Chapter III,
Theorem 5.1, printed pp. 212–213 (PDF pp. 226–227), shows, for prime cyclic
degree and representations induced from cuspidal ones, that a weak lift is a
strong lift. Clause N′ of `CyclicStrongBaseChangeSupportStatement` is the
Library's support form of that theorem at a place with a unique place above
it: it gives the upper relation for the multiset
`sF.bind (fun x => Ch x.1 x.2)`.

The intended derivation of the present statement combines N′ with two
further facts. First, an isobaric datum has at most one attached support at
a given place and field identification: the constituents of two enumerations
match occurrence by occurrence, irreducible local components of the same
cuspidal class are equivalent, and an irreducible representation of
`GL_n` has a unique supercuspidal support (Zelevinsky, *Induced
representations of reductive p-adic groups II* (1980), source
`zelevinsky-1980-induced-ii`, Proposition 1.10, printed p. 174, PDF p. 11).
This identifies the multiset of N′ with `sE`. Second, additivity of
`localSupportLattice` and `cyclicBaseChangeLatticeMap` turns the multiset
equality into the lattice identity. The statement applies whenever a cyclic
extension of number fields of degree `S.degree` realizes the local step `S`
at a place with a unique place above it, as when a cyclic local step is
globalized.

## Universes

The six universe parameters are independent: `uK` for the local fields,
`uV` for the genuine local supercuspidal classes, `uF` and `uE` for the
global fields `F` and `E`, and `uP` and `uQ` for the spectral presentations
over `F` and `E`. The local support relations use actual local
representation carriers in `max uK uV`.

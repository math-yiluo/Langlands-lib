# Transfer from `GL_{r+1}` to a central division algebra, from two inputs (statement)

This module states one proposition,
`Langlands.Shimura.HarrisClozel.DivisionAlgebraSupercuspidalGlobalTransferReductionStatement`,
and contains no proof.

## Statement

```
DivisionAlgebraSupercuspidalGlobalTransferReductionStatement : Prop :=
  DivisionOutsideComponentsPlaceLevelStatement →
    JacquetLanglandsCharZeroStatement.{0, 0, 0} →
      DivisionAlgebraSupercuspidalGlobalTransferStatement
```

- `DivisionOutsideComponentsPlaceLevelStatement` (namespace
  `Langlands.Automorphic.DivisionHeckeClass`, module
  `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement`): let `A` be a central
  division algebra of dimension `(r + 1)²` over a number field `E` with connected reductive unit
  group scheme `G'`, and `Ω` a finite set of finite places at each of which `E_v ⊗ A` is a
  division algebra or is isomorphic to `M_{r+1}(E_v)`. Fix charts `E_p ⊗ A ≃ M_{r+1}(E_p)` at the
  finite places `p ∉ Ω`, characters `χ_p` of the spherical Hecke algebras of `GL_{r+1}(E_p)` for
  `p ∉ Ω`, and an irreducible unitary representation `σ` of `G'(E_∞)`. Then for each `v ∈ Ω`
  there is one open subgroup `U` of `G'(E_v)` such that every closed irreducible summand of
  `L²([G'])` with spherical Hecke character `χ_p` at every `p ∉ Ω` (read through the chart at `p`)
  and containing an isometric copy of `σ` has a nonzero vector fixed by `U` (after
  Deligne–Kazhdan–Vignéras, B.1.e, Corollary).
- `JacquetLanglandsCharZeroStatement` (module `Langlands.JacquetLanglands.Statements`): the local
  Jacquet–Langlands correspondence in characteristic zero.
- `DivisionAlgebraSupercuspidalGlobalTransferStatement` (module of the same name in
  `Langlands/Shimura/Unitary/`): for a central division algebra `A` of dimension `(r + 1)²` over a
  number field `F`, division at two distinct finite places `v₀`, `v₁`, split at every other finite
  place and over the infinite adele ring (`IsTwoPlaceDivisionDatum`), every presentation of a
  cuspidal realization of `GL_{r+1}` with unitary central character and band unitary form in the
  source class (`IsSupercuspidalTransferSource`: trivial on the positive split centre,
  irreducible and admissible components, supercuspidal at `v₀`, square-integrable at `v₁`) has a
  closed irreducible summand of the canonical quotient `L²` of `Aˣ` in the global transfer relation
  `IsDivisionAlgebraGlobalTransfer` with it.

The fields, algebras and local carriers are in `Type 0`, as in the target.

## Why the implication holds

1. `DivisionOutsideComponentsPlaceLevelStatement` implies the finiteness of the Hecke class of a
   cuspidal realization on the division side (`DivisionAlgebraHeckeClassFinitenessStatement`,
   Deligne–Kazhdan–Vignéras, B.1.d–e) through the Library reductions
   `divisionHeckeClassPlaceLevelReduction`, `divisionHeckeClassCommonLevelReduction` and
   `divisionAlgebraHeckeClassFinitenessReduction`, whose remaining premises (compactness of the
   quotient of the units, finiteness at fixed level, archimedean isotypy) are Library theorems.
2. The transfer itself is the simple trace comparison argument with a supercuspidal coefficient
   test at `v₀` and regular elliptic support at `v₁` (Deligne–Kazhdan–Vignéras, B.1.a–c, f;
   Clozel, Théorème 3.3 (i)): the trace identity, the isolation of the Hecke characters outside
   a finite set, the finiteness of the division-side fibre, and the selection at `v₀` and `v₁` by
   matching tests and the local correspondence give a division summand whose components are the
   local transfers of those of the cuspidal realization. The remaining inputs of the argument
   (the simple trace comparison, the restricted trace factorization, the spectral decompositions,
   the archimedean statements and the local matching statements) are Library theorems.
3. The square integrability at `v₀` asked there follows from supercuspidality and the
   unitarizability of the local components of a realization with unitary central character.

## Sources

- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984
  (`bdkv-1984-representations-local-field`): Section B.1.a–f, printed pp. 78–81 (PDF pp. 82–85).
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991) (`clozel-1991-selfdual-galois`): Théorème 3.3 (i),
  printed p. 108 (PDF p. 13).

This is derived content: the proposition records that the target follows from the two premises,
by the cited argument.

## Boundary

This module states the implication and does not prove it. It does not prove any premise.

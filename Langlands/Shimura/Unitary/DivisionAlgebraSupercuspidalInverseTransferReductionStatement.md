# Transfer to `GL_{r+1}` of the supercuspidal division class, from three inputs (statement)

This module states one proposition,
`Langlands.Shimura.HarrisClozel.DivisionAlgebraSupercuspidalInverseTransferReductionStatement`,
and contains no proof.

## Statement

```
DivisionAlgebraSupercuspidalInverseTransferReductionStatement : Prop :=
  DivisionOutsideComponentsPlaceLevelStatement →
    SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0} →
      JacquetLanglandsCharZeroStatement.{0, 0, 0} →
        DivisionAlgebraSupercuspidalInverseTransferStatement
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
- `SupercuspidalCoefficientDivisionMatchingTraceStatement` (module
  `Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement`): for a
  square-integrable supercuspidal `π` of `GL_n(F)` with Jacquet–Langlands partner `τ`, the
  determinant cutoff of an inverse coefficient of `π` and a rescaled reduced-norm cutoff of an
  inverse coefficient of `τ` with the same value at the identity match, the first has vanishing
  constant terms, and `tr π(f) = (-1)^(n-1) tr τ(f')`.
- `JacquetLanglandsCharZeroStatement` (module `Langlands.JacquetLanglands.Statements`): the local
  Jacquet–Langlands correspondence in characteristic zero.
- `DivisionAlgebraSupercuspidalInverseTransferStatement` (module of the same name in
  `Langlands/Shimura/Unitary/`): for a central division algebra `A` of dimension `(r + 1)²` over a
  number field `F`, division at two distinct finite places `v₀`, `v₁`, split at every other finite
  place and over the infinite adele ring (`IsTwoPlaceDivisionDatum`), every closed irreducible
  summand `T` of the canonical quotient `L²` of `Aˣ` whose component at `v₀` is the local
  Jacquet–Langlands partner of a supercuspidal representation (`IsSupercuspidalDivisionSummand`)
  is in the global transfer relation (`IsDivisionAlgebraGlobalTransfer`) with a spectral
  presentation of a cuspidal realization of `GL_{r+1}` over `F` that is trivial on the positive
  split centre, has a unitary central character and the band unitary form, and whose components
  are irreducible and admissible, supercuspidal at `v₀` and square-integrable at `v₁`
  (`IsSupercuspidalTransferSource`).

The fields, algebras and local carriers are in `Type 0`, as in the target.

## Why the implication holds

The argument adapts that of Deligne–Kazhdan–Vignéras, B.1, and of Flath, Corollary 6.4, to a
class with a supercuspidal component at the division place `v₀`; the selection at `v₀` uses
matching cutoff coefficients in place of a supercuspidal test at an auxiliary split place.

1. As for `DivisionAlgebraSupercuspidalUniquenessReductionStatement`, the normalized range
   comparison (`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`, proved in the
   Library), the exact restricted trace factorization and the isolation of the outside factors
   (DKV B.1.a–b) give, for each summand `i₀` of a Hilbert sum decomposition of `L²([Aˣ])` and a
   finite set `T₀ ∋ v₀, v₁`, an identity of finite sums of products of characters at `v₀` and `v₁`
   over the fibre of `i₀`: the summands of `L²([Aˣ])` and of the cuspidal `L²([GL_n])` with the
   Hecke characters of `i₀` off `T₀`, its archimedean component and its characters at the places
   of `T₀ ∖ {v₀, v₁}`. The division side is finite by `DivisionOutsideComponentsPlaceLevelStatement`
   (DKV B.1.d–e); the split side has at most one element by strong multiplicity one, and its
   members are generic (DKV B.1.c).
2. If the component of `i₀` at `v₀` is the partner `τ` of a supercuspidal `π`, the matching cutoff
   coefficients of `SupercuspidalCoefficientDivisionMatchingTraceStatement`, central translates,
   the elliptic vanishing of generic characters that are not essentially square-integrable
   (DKV B.1.c 2)) and the character relation of the local correspondence turn the identity into a
   count (DKV B.1.f): the split side of the fibre has a member `j`, a cuspidal summand of
   `L²([GL_n])` whose component at `v₀` is `π`, whose component at `v₁` is square-integrable with
   a partner equivalent to the component of `i₀` at `v₁`, whose characters at the places of
   `T₀ ∖ {v₀, v₁}` are those of `i₀` (so its components there are equivalent to those of `i₀`
   through the charts, by the linear independence of characters), whose spherical Hecke characters
   off `T₀` are those of `i₀` (so its components there are equivalent to those of `i₀`), and whose
   archimedean component is that of `i₀` (Flath, Corollary 6.4).
3. A closed irreducible `T` in the class is the summand `i₀` of the decomposition onto which it
   projects nontrivially, by the rigidity argument recorded in
   `DivisionAlgebraSupercuspidalUniquenessReductionStatement`.
4. The summand `j` is the `L²` closure of a cuspidal realization `S` of `GL_n` trivial on the
   positive split centre, with a unitary central character, the band unitary form and a spectral
   presentation whose components are, in the charts of the local points, those of `j` (the
   realization of cuspidal summands is the Library theorem
   `generalLinearCanonicalCuspidalSummandRealization`). Its components are then
   supercuspidal at `v₀` and square-integrable at `v₁`, and the local correspondences of step 2
   are the local transfer relations of `IsDivisionAlgebraGlobalTransfer` between `T` and the
   presentation at every finite place and at infinity.

## Sources

- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984
  (`bdkv-1984-representations-local-field`): Section B.1.a–f, printed pp. 78–81 (PDF pp. 82–85).
- D. Flath, *A comparison of the automorphic representations of GL(3) and its twisted forms*,
  Pacific J. Math. 97 (1981) (`flath-1981-gl3-twisted-forms`): Corollary 6.4 and Lemma 6.5,
  printed pp. 398–399.
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991) (`clozel-1991-selfdual-galois`): Théorème 3.3 (i)–(ii),
  printed p. 108 (PDF p. 13).

This is derived content: the proposition records that the target follows from the three
premises, by the adaptation of the cited proofs described above.

## Boundary

This module states the implication and does not prove it. It does not prove any premise.

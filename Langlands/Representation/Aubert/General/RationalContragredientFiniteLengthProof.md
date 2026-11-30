# Smooth contragredients of finite-length representations of `G(F)`: proof

Module `Langlands.Representation.Aubert.General.RationalContragredientFiniteLengthProof`.

The theorem `Langlands.Aubert.General.rationalPointsContragredientFiniteLength`
proves exactly `RationalPointsContragredientFiniteLengthStatement.{u, uV}`
(module `Langlands.Representation.Aubert.General.PrerequisiteStatements`,
[statement](PrerequisiteStatements.md)). The universes stay independent: `u` is
the universe of the field and the group scheme, and `uV` is the universe of the
representation carriers.

```
theorem rationalPointsContragredientFiniteLength :
    RationalPointsContragredientFiniteLengthStatement.{u, uV}
```

## What is proved

Take a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`, a group scheme
`G : GroupScheme (Spec (CommRingCat.of F))` and `hG : IsConnectedReductive G`.
Give `G(F) = RationalPoint F G.X` the topology `rationalPointTopology F G.X`,
which the statement fixes with `letI`, and take any instance
`IsTopologicalGroup (RationalPoint F G.X)` for this topology, which the
statement quantifies over because `SmoothRep.contragredient` needs it. Then
`ContragredientPreservesFiniteLength.{u, uV} (RationalPoint F G.X)` holds: for
every smooth complex representation `A : SmoothRep.{0, u, uV} ℂ G(F)` of finite
length (`A.HasFiniteLength`: finite composition length as a module over the
group algebra `ℂ[G(F)]`), its smooth contragredient `A.contragredient` has
finite length.

The theorem covers the whole statement. The local field can have
characteristic zero or positive characteristic. The group `G` can be any
connected reductive group, including nonsplit, non-quasi-split and anisotropic
groups. The theorem has no hypotheses beyond the binders of the statement, and
admissibility of `A` is proved, not assumed. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

The proof fixes `F`, `G` and `hG`. It sets up the same local instances as the
statement: `IsAffineHom G.X.hom` from `hG.isAffineHom`, `IsAffine G.X.left`
from `isAffine_of_isAffineHom`, and the topology `rationalPointTopology F G.X`.
It introduces the statement's `IsTopologicalGroup` instance, and adds
`Smooth G.X.hom` from `hG.smooth`, which gives `LocallyOfFiniteType G.X.hom`.
For a finite-length `A` with proof `hA`, the conclusion is one application:

```
A.contragredient_hasFiniteLength
  (Plancherel.rationalPoint_compactOpenCofinal F G)
  (rationalPointsFiniteLengthAdmissible.{u, uV} F G hG A hA) hA
```

It uses three published theorems.

- **Compact-open cofinality of `G(F)`.**
  `Langlands.Plancherel.rationalPoint_compactOpenCofinal` (module
  `Langlands.Representation.Plancherel.RationalModerateGrowthUniformization`)
  proves, for every group scheme over `F` whose underlying scheme is affine and
  locally of finite type, that every open subgroup of the rational points with
  the topology `rationalPointTopology F G.X` contains a compact open subgroup
  (`CompactOpenCofinal`). Its proof applies van Dantzig's theorem
  (`Topology.LocallyProfiniteProof.vanDantzig`) to
  `BruhatTits.rationalPoint_isLocallyProfinite`, with the topological-group
  structure `rationalPoint_isTopologicalGroup`.
- **Admissibility (Renard VI.6.3 with VI.2.2).**
  `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible` (module
  `Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof`,
  [proof](RationalFiniteLengthAdmissibleProof.md)) proves
  `RationalPointsFiniteLengthAdmissibleStatement.{u, uV}`. It is applied at the
  same `F`, `G`, `hG`, at the same carrier universe `uV` and with the same
  topology, so it gives `A.IsAdmissible`. Its proof applies the length induction
  `SmoothRep.isAdmissible_of_finiteLength_of_irreducible` to Jacquet's theorem
  `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible`.
- **Finite length of admissible smooth duals.**
  `Langlands.SmoothRep.contragredient_hasFiniteLength` (module
  `Langlands.Representation.Smooth.Contragredient.FiniteLengthProof`,
  [proof](../../Smooth/Contragredient/FiniteLengthProof.md)) holds for any
  topological group with `CompactOpenCofinal`. For an admissible finite-length
  smooth complex representation it proves that the smooth contragredient has
  finite length. Its proof inducts on the length of the corresponding module
  `M` over the group algebra, with a finite-length submodule `N` and simple
  quotient `M ⧸ N` at each step.
  - `isAdmissible_iff_of_shortExact` makes `N` and `M ⧸ N` admissible, so the
    induction hypothesis applies to `N`.
  - `SmoothRep.isIrreducible_contragredient_iff` (module
    `Langlands.Representation.Category.Contragredient`) makes the smooth dual of
    the admissible irreducible quotient irreducible, so it has length one. This
    uses smooth biduality of admissible representations under compact-open
    cofinality.
  - The dual maps reverse the short exact sequence:
    `contragredientMap_injective_of_surjective`,
    `contragredientMap_surjective_of_injective_of_compact_cofinal` and
    `contragredientMap_exact_of_surjective` give injectivity, surjectivity and
    exactness, and Mathlib's `Module.length_eq_add_of_exact` adds the two finite
    lengths.

The statement's `IsTopologicalGroup` instance is the one used to form
`A.contragredient` and to apply `SmoothRep.contragredient_hasFiniteLength`.
`CompactOpenCofinal` is a property of the group and its topology alone, so the
cofinality theorem applies with the statement's instance as well.

## Dependencies on representation-theoretic results

The dependencies below were checked at Library commit
`20200b7e8cbaed9d5318c8f709fc813e536a81d4` on 30 November 2026. The check was a
traversal of declarations, not of imports. It started from the theorem and
repeatedly expanded each reached constant defined in a module under `Langlands`
with `Lean.ConstantInfo.getUsedConstantsAsSet`, which covers its type and its
value. It did not expand constants from Lean or Mathlib. It placed each
constant in its module with `Environment.getModuleIdxFor?`.

- The traversal reached 90,491 constants defined in 7,209 modules under
  `Langlands`. Of these, 766 constants in 102 modules are in modules under
  `Langlands.Representation`.
- Started from `SmoothRep.contragredient_hasFiniteLength` alone, the same
  traversal reaches 138 constants in 23 modules, all under
  `Langlands.Representation`. Started from
  `Plancherel.rationalPoint_compactOpenCofinal` alone, it reaches 263
  constants in 31 modules, none of them under
  `Langlands.Representation.Classification`.
- Exactly four reached constants are defined in a module under
  `Langlands.Representation.Classification`, all in
  `Langlands.Representation.Classification.SupercuspidalContragredientAux`:
  `Langlands.isIrreducible_smoothContragredient_iff_of_bidual`,
  `Langlands.isIrreducible_of_smoothContragredient`,
  `Langlands.isIrreducible_iff_of_equiv` and
  `Langlands.eq_zero_of_smoothDual_annihilates`. They are reached through
  `SmoothRep.isIrreducible_contragredient_iff`. They are lemmas about smooth
  duals of representations of an arbitrary topological group. The first three
  transfer irreducibility between a representation and its smooth
  contragredient, or along an equivalence of representations, and the last
  turns injectivity of the smooth bidual map into separation of vectors by
  smooth functionals. Injectivity of the smooth bidual maps and bijectivity of
  the representation's bidual map are explicit hypotheses of these lemmas.
  They are not classification theorems for `GL_n` or for any other group, and
  no other constant of a classification module is reached.
- The representation-theoretic inputs that were reached lie in these module
  families:
  - `Smooth.Contragredient`, `Smooth.Admissibility`, `Smooth.SmoothPart`,
    `Smooth.FixedVectors`, `Smooth.Transfer`, `Dual.Definitions`,
    `Category.Basic` and `Category.Contragredient`: the smooth dual, its
    exactness, biduality, admissibility and the two length inductions.
  - `Compact`: averaging over compact open subgroups.
  - `Jacquet`, `CuspidalSupport`, `CompactCoefficient`, `Induction`,
    `Exponents`, `Schur` and the `Aubert.General` and `Plancherel` modules that
    build the Jacquet–Cartan datum on `G(F)` and prove admissibility of its
    irreducible representations.

Importing a module does not make its declarations dependencies. The import
closure of this module is larger than the traversal. It contains further
classification modules, for example
`Langlands.Representation.Classification.SupercuspidalContragredientStatement`,
which `SupercuspidalContragredientAux` imports, but the traversal reaches no
declaration of a classification module other than the four lemmas above.

## Provenance

The source is D. Renard, *Représentations des groupes réductifs p-adiques*,
French version dated 9 July 2026 (source id
`renard-2026-representations-groupes-reductifs-padiques`). Renard does not
state this result as one theorem; the statement's companion derives it from
the following passages. A finite-length representation is admissible (VI.6.3,
printed pp. 178–179, with VI.2.2, printed p. 140). The smooth dual is exact
(I.4.1 Lemme, printed p. 23, read through III.1.6, printed p. 61). The smooth
dual of an admissible simple module is simple (I.5.1 Corollaire, printed p. 26,
translated through III.1.7, printed p. 62).
Induction on length then gives finite length of the smooth dual.

The Lean proof follows this route: the admissibility theorem supplies VI.6.3,
and `SmoothRep.contragredient_hasFiniteLength` carries out the exactness,
simple-dual and length-induction steps under compact-open cofinality, which
`Plancherel.rationalPoint_compactOpenCofinal` proves for `G(F)`.

This file adds no mathematics of its own. Its proof composes the published
Library theorems named above.

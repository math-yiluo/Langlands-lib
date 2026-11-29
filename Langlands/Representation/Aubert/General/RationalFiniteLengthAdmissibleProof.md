# Finite length implies admissible for the rational points of reductive groups: proof

Module `Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof`.

The theorem `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible`
proves exactly `RationalPointsFiniteLengthAdmissibleStatement.{u, uV}` (module
`Langlands.Representation.Aubert.General.PrerequisiteStatements`,
[statement](PrerequisiteStatements.md)). The universes stay independent: `u` is
the universe of the field and the group scheme, and `uV` is the universe of the
representation carriers.

```
theorem rationalPointsFiniteLengthAdmissible :
    RationalPointsFiniteLengthAdmissibleStatement.{u, uV}
```

## What is proved

Take a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`, a group scheme
`G : GroupScheme (Spec (CommRingCat.of F))` and `hG : IsConnectedReductive G`.
Give `G(F) = RationalPoint F G.X` the topology `rationalPointTopology F G.X`,
which the statement fixes with `letI`. Let `A : SmoothRep.{0, u, uV} ℂ G(F)` be a
smooth complex representation of finite length (`A.HasFiniteLength`: finite
composition length as a module over the group algebra `ℂ[G(F)]`). Then `A` is
admissible (`A.IsAdmissible`): `A` is smooth, and for every open subgroup `K` of
`G(F)` the space of `K`-fixed vectors is finite-dimensional over `ℂ`.

The theorem covers the whole statement. The local field can have
characteristic zero or positive characteristic. The group `G` can be any
connected reductive group, including nonsplit, non-quasi-split and anisotropic
groups. The theorem has no hypotheses. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

The proof fixes `F`, `G` and `hG`. It then sets up the same local instances as
the statement: `IsAffineHom G.X.hom` from `hG.isAffineHom`, `IsAffine G.X.left`
from `isAffine_of_isAffineHom`, and the topology `rationalPointTopology F G.X`.
After that it is one application:

```
SmoothRep.isAdmissible_of_finiteLength_of_irreducible
  (Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, uV} F G hG)
```

It uses two published theorems.

- **Irreducible representations (Renard VI.2.2, Jacquet's theorem).**
  `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` (module
  `Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof`,
  [proof](../../CuspidalSupport/UniformAdmissibilityProof.md)) proves
  `RationalPointsIrreducibleAdmissibleStatement.{u, v}` for every `v`
  ([statement](IrreducibleAdmissibleStatement.md)). It is used here at
  `v = uV`. At `F`, `G`, `hG` it says: with the same pinned topology, every
  irreducible object of `SmoothRep.{0, u, uV} ℂ G(F)` is admissible. Its proof
  takes two steps:
  - `Langlands.Aubert.General.rationalPointsJacquetCartanDatum_of` builds a
    Jacquet–Cartan datum on `G(F)`. It uses three proved theorems:
    `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`,
    `Langlands.GroupScheme.standardCocharacter` and
    `Langlands.GroupScheme.standardParabolicOrder`.
  - `Langlands.Aubert.General.rationalPointsIrreducibleAdmissible_of_jacquetCartanDatum`
    applies `Langlands.SmoothRep.isAdmissible_of_jacquetCartanDatum` to that
    datum.
- **Induction on length.**
  `Langlands.SmoothRep.isAdmissible_of_finiteLength_of_irreducible` (module
  `Langlands.Representation.Smooth.Admissibility.FiniteLengthReduction`) holds
  for any group with any topology and any coefficient field. Its hypothesis is
  that every irreducible smooth representation in one carrier universe is
  admissible. Its conclusion is that every finite-length smooth representation
  in that universe is admissible. The proof passes to the module `M` over the
  group algebra that corresponds to the representation, and inducts on the
  finite length of `M`.
  - A zero module is admissible.
  - Otherwise, by the inductive definition of finite length (`IsFiniteLength`),
    `M` has a finite-length submodule `N` with simple quotient `M ⧸ N`. Both
    `N` and `M ⧸ N` are smooth. The induction hypothesis makes `N`
    admissible.
  - The quotient corresponds to an irreducible smooth representation, so the
    hypothesis makes it admissible.
  - `Langlands.isAdmissible_of_extension` (module
    `Langlands.Representation.Smooth.Admissibility.Extension`) then makes `M`
    admissible. Fix an open subgroup `K`. The `K`-fixed vectors of `M` map to
    those of `M ⧸ N`. The kernel of this map lies in the image of the
    `K`-fixed vectors of `N`. The image of the map is a subspace of the
    finite-dimensional fixed space of `M ⧸ N`. The kernel is a subspace of the
    image of the finite-dimensional fixed space of `N`. So both are finitely
    generated, and hence so is the fixed space of `M`. This argument does not
    need the map on fixed vectors to be surjective.

  A last step moves admissibility from the group-algebra module back to `A`.
  It uses the bijective intertwiner `representationToModuleIntertwiner`
  together with `isSmooth_of_surjective` and `isAdmissible_of_injective`.

The two theorems are applied in the same carrier universe `uV` and with the
same topology on `G(F)`. So the irreducible case is exactly the hypothesis of
the length induction, and the conclusion is exactly the inner clause of the
target.

## Dependencies on representation-theoretic results

The dependencies below were checked at Library commit
`19fb2c25ab3dc0b2e83bebdca35724e7a62d864a` on 28 November 2026. The check was a
traversal of declarations, not of imports. It started from the theorem and
repeatedly expanded each reached constant defined under `Langlands` with
`Lean.ConstantInfo.getUsedConstantsAsSet`, which covers its type and its value.
It did not expand constants from Lean or Mathlib. It placed each constant in
its module with `Environment.getModuleIdxFor?`.

- The traversal reached 90,409 constants defined under `Langlands`, in 7,191
  modules. Of these, 685 constants in 85 modules are under
  `Langlands.Representation`.
- No reached constant is defined in a module under
  `Langlands.Representation.Classification`.
- The representation-theoretic inputs that were reached lie in these modules:
  - `Smooth.Admissibility`: the length induction and extension closure above,
    and the Jacquet–Cartan admissibility argument
    `Langlands.isAdmissible_of_jacquetCartanDatum`.
  - `Jacquet.Coinvariants`, `Jacquet.SmoothTwist`,
    `Jacquet.StandardCasselmanUniformAsymptotics` and
    `Jacquet.StandardCentralContraction`.
  - `Schur.CountableDimensionProof` (`Langlands.countableDimensionalSchur`).
  - `CuspidalSupport.QuasicuspidalEmbeddingProof` and
    `CuspidalSupport.QuasicuspidalLeviAdmissibilityProof`.
  - `Compact.Definitions`, `Compact.FiniteMean`,
    `Compact.OrbitMeanTranslation` and `Compact.ProjectionProof` (averaging
    over compact open subgroups).
  - `CompactCoefficient.AdmissibleComplement` and
    `Induction.CompactQuotientProof`.
  - `Exponents.PresentationConeContractionProof`.
  - The `Aubert.General` modules that build the Jacquet–Cartan datum, among
    them `RationalJacquetCartanDatum`, `JacquetCartanAssembly`,
    `RationalCartanLatticeModel`, `CartanLatticeContraction` and
    `RationalIwasawaCartan`.
- The `Langlands.Representation.Plancherel` modules that were reached hold
  valuation, lattice, character-topology, norm-kernel and Cartan-comparison
  lemmas about `G(F)` and its tori.

Importing a module does not make its declarations dependencies. The import
closure of this module is larger than the traversal and contains
classification modules, but the traversal reaches none of their declarations.

## Provenance

The source is D. Renard, *Représentations des groupes réductifs p-adiques*,
French version dated 9 July 2026 (source id
`renard-2026-representations-groupes-reductifs-padiques`), VI.6.3, printed
pp. 178–179 (PDF pp. 184–185). The theorem there states that a smooth
representation has finite length if and only if it is finitely generated and
admissible. This file proves only that finite length implies admissible. It
proves neither that finite length implies finitely generated nor the converse
(Howe's theorem).

Renard's proof of this direction inducts on the length. Irreducible
representations are admissible by VI.2.2 (printed p. 140), and the inductive
step uses the exactness of `V ↦ V^K` for compact open subgroups `K` (III.1.5,
printed pp. 60–61) and the induction hypothesis. Renard III.1.7 (printed p. 62)
defines admissibility by finite-dimensional fixed spaces for every open
subgroup, as the Library does (`SmoothRep.IsAdmissible`), and shows that it
suffices to test compact open subgroups. The Lean proof follows the same
induction on length, but its inductive step treats every open subgroup `K`
directly, without restricting to compact open ones. It bounds the fixed space
of the representation by the kernel and the image of the map to the fixed
space of the quotient: the image lies in the fixed space of the quotient, and
the kernel lies in the image of the fixed space of the submodule. It does not
use exactness of fixed vectors or surjectivity of that map.

This file adds no mathematics of its own. Its proof composes the published
Library theorems named above.

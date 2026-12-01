# Renard VII.1.3: the unitarizable-constituent step

Module `Langlands.Representation.Exponents.MaximalLeviUnitarizableConstituentProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`. The module proves the published
proposition `MaximalLeviSupercuspidalUnitarizableConstituentStatement` (module
`Langlands.Representation.Exponents.MaximalLeviReducibilityUnitaryInputs`) by

```lean
theorem maximalLeviSupercuspidalUnitarizableConstituent :
    MaximalLeviSupercuspidalUnitarizableConstituentStatement.{u, v}
```

with the field universe `u` and the representation-carrier universe `v` independent.

The source is David Renard, *Représentations des groupes réductifs p-adiques*, French
version of 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`: the proof of VII.1.3 (printed
pp.224–226, PDF pp.230–232), with Casselman's criterion VII.1.2 (PDF p.227), VI.5.3–VI.5.4
(PDF p.179) and IV.3.2 (PDF pp.105–106).

## What is proved

Let `k : Type u` be a nonarchimedean local field (with `T2Space k`) and `G` a connected
reductive group over `k`. Give `G(k)` the point topology
`RationalPointFamily.pointTopology`, and assume it is locally compact and nonarchimedean.
Let `p : P ⟶ G` be an actual rational parabolic that is proper (`¬ IsIso p`) and maximal:
every factorization `j ≫ q = p` through a rational parabolic `q` has `j` or `q` an
isomorphism. Let `l : M ⟶ P` be a rational Levi subgroup and `r : U ⟶ P` a matching
geometric unipotent radical, with `subgroupMultiplication l r` an isomorphism, and give
`M(k)` the topology `leviPointTopology l hl`. Let `ρ : SmoothRep.{0,u,v} ℂ (rationalPoints M)`
be irreducible and supercuspidal: its normalized Jacquet module along every proper actual
rational parabolic of `M` is trivial. Write `π` for
`(leviInductionFunctor p l r hp hr hl hmul).obj ρ`. Assume that

- `ρ` has no unitary central character
  (`IsEmpty (UnitaryCentralCharacter ρ.representation)`),
- `π` is not irreducible, and
- `π` has a unitary central character.

Then there is an irreducible, unitarizable `W : SmoothRep.{0,u,max u v} ℂ (rationalPoints G)`
with either an injective morphism `W ⟶ π` or a surjective morphism `π ⟶ W`.

The theorem has no premises. The statement's binders, topologies and universes are used
unchanged.

## Implemented proof

The proof is one term that composes theorems of the Library. The outer step is
`maximalLeviSupercuspidalUnitarizableConstituent_of_positiveConstituent_sufficiency`
(module `Langlands.Representation.Exponents.MaximalLeviUnitarizableConstituentLeafReduction`).
It derives the target from three statements:

1. `MaximalLeviSupercuspidalPositiveConstituentStatement.{u, v}`: `π` has an irreducible
   subrepresentation or quotient `W` all of whose normalized Jacquet exponents, along every
   actual rational parabolic and compatible root presentation, have normalized real part in
   the strictly positive root cone;
2. `ArbitraryParabolicCasselmanSufficiencyStatement.{u, max u v}`, the sufficiency half of
   Casselman's criterion (VII.1.2);
3. `RationalPointsIrreducibleAdmissibleStatement.{u, max u v}`, Jacquet's theorem that
   irreducible smooth representations are admissible (VI.2.2).

Inside that step, `W` gets a unitary central character from `π`
(`unitaryCentralCharacterOfInjective` or `unitaryCentralCharacterOfSurjective`). It is
admissible by (3) and square-integrable modulo the centre by (2). Then
`rationalSquareIntegrableUnimodularForm` gives it an invariant positive form (IV.3.2), with
the trivial modular character from the proved
`RationalPointFamily.rationalReductiveUnimodularity` and `standardCocharacter`.

The three statements are supplied as follows.

- **Positive constituent.** `maximalLeviSupercuspidalPositiveConstituent_of_levi` (module
  `Langlands.Representation.Exponents.MaximalLeviUnitarizableConstituentReduction`) is applied
  to two reductions.
  - `maximalLeviSupercuspidalExponentTransfer_of_geometricLemma` (module
    `Langlands.Representation.Exponents.MaximalLeviSupercuspidalExponentTransferReduction`),
    applied to the proved `representedGeometricLemma` and `maximalLeviContainment`.
  - `maximalLeviSupercuspidalLeviPositiveConstituent_of_geometricLemma` (module
    `Langlands.Representation.Exponents.MaximalLeviSupercuspidalLeviPositiveConstituentReduction`),
    applied to `representedGeometricLemma`, the length-two statement below, and the proved
    `maximalLeviConeComplement`, `parabolicSelfNormalizer` and
    `centerSplitComponentCompactness`.

  The length-two statement `MaximalLeviSupercuspidalInductionLengthTwoStatement.{u, v}`
  (VI.5.3–VI.5.4: the reducible `π` is an extension of two irreducibles) is
  `maximalLeviSupercuspidalLengthTwo_of_lengthBound` (module
  `Langlands.Representation.Exponents.MaximalLeviSupercuspidalLengthTwoReduction`) applied
  to the proved length bound `maximalLeviSupercuspidalInductionLengthBound` (module
  `Langlands.Representation.Exponents.MaximalLeviSupercuspidalLengthBoundProof`; VI.5.4 with
  V.4.8, length at most two).
- **Casselman sufficiency.** `arbitraryParabolicCasselmanSufficiency_of_jointSpecialCompactBasis`
  (module `Langlands.Representation.Exponents.CasselmanSufficiencyReduction`), applied to the
  proved joint special-compact basis theorem
  `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence` (module
  `Langlands.BruhatTits.SpecialCompact.JointBasisProof`; Renard V.5.1–V.5.2), at carrier
  universe `max u v`.
- **Admissibility.** `rationalPointsIrreducibleAdmissible_of_jacquetCartanDatum` (module
  `Langlands.Representation.Aubert.General.IrreducibleAdmissibleOfDatum`), applied to
  `rationalPointsJacquetCartanDatum_of` (module
  `Langlands.Representation.Aubert.General.RationalJacquetCartanDatum`). The latter receives
  `jointSpecialCompactBasisExistence` and the proved `standardCocharacter` and
  `standardParabolicOrder`. It is used at carrier universe `max u v`.

The carrier universe `max u v` is that of the induced representation `π`.

## Relation to the source

Renard's setting (printed p.224, PDF p.230): `M` is a standard maximal Levi subgroup,
`W(M, *) = {1, w}`, `M′ = w·M`, `P′` is the standard parabolic with Levi factor `M′`, and
`ρ′ = ρ^w`. After an unramified twist (as in the proof of VI.8.5) `π = i_P ρ` has a unitary
central character; the statement here assumes this. The proof of VII.1.3 has two branches.

**Branch `M ≠ M′`** (printed pp.224–225, PDF pp.230–231).

1. By VI.5.3 the only nonzero proper standard Jacquet modules of `π` are `r_P π = ρ` and
   `r_{P′} π = ρ′`. By VI.5.4 the reducible `π` has length two,
   `0 → π₁ → π → π₂ → 0` (VII.1.3.2). Exactness of the Jacquet functors, adjunction and the
   faithfulness of the functor `R` of Lemma VI.7.2 give `r_P π₁ = ρ`, `r_P π₂ = 0`,
   `r_{P′} π₁ = 0` and `r_{P′} π₂ = ρ′`.
2. Since `A_M / A_G` is one-dimensional, the central character `χ` of `ρ` satisfies exactly
   one of: `|χ(a)| = 1` for all `a ∈ A_M`; `|χ(a)| > 1` for all `a ∈ A_M^{++}`;
   `|χ(a)| < 1` for all `a ∈ A_M^{++}`. The first case is excluded here, because the central
   character of `ρ` is not unitary.
3. If `|χ| < 1` on `A_M^{++}`, Casselman's criterion VII.1.2 applies directly to the
   subrepresentation `π₁`: `r_Q π₁ = 0` for every proper standard parabolic `Q ≠ P`,
   `r_P π₁ = ρ`, and the central character of `π₁`, which is that of `π`, is unitary. So
   `π₁` is square-integrable modulo the centre, hence unitary (IV.3.2).
4. If `|χ| > 1` on `A_M^{++}`, Renard replaces `ρ` by its contragredient `ρ̃`, which falls
   under the case `< 1`, and applies the argument of step 3 to the induction of `ρ̃`.
   Dualizing the subrepresentation obtained there gives the quotient `π₂` of the original
   induction `π`.
5. Renard then derives a contradiction from the unitarity of this constituent, with
   (VI.9.6.2) and `r_{P′} π₁ = 0`, so this branch does not occur.

**Branch `M = M′`** (printed pp.225–226, PDF pp.231–232). Here `P′ = P` and `w·P = P̄`. If
`ρ ≃ ρ′` the conclusion of VII.1.3 is immediate and Renard does not use a constituent.
Otherwise VI.3.6 gives `r_P π = ρ ⊕ ρ′`, `π` again has length two as in (VII.1.3.2), and
exactness gives `r_P π₁ = ρ` and `r_P π₂ = ρ′`. "As above", Casselman's criterion shows that
`π₁` is square-integrable modulo the centre (after passing to the contragredient in the case
`|χ| > 1`), and Renard uses this to identify `ρ′` with `ρ^h`.

The statement proved here is the common step of both branches: from the length-two
sequence, an irreducible unitarizable subrepresentation or quotient. The Lean proof does not
split into the branches `M ≠ M′` and `M = M′`, and covers the case `ρ ≃ ρ′` as well. It keeps
the length-two sequence, Casselman's criterion VII.1.2 and IV.3.2. The case analysis of
steps 2–4 and the Jacquet-module computations of both branches are replaced by the two
reductions used for the positive constituent:

- `maximalLeviSupercuspidalLeviPositiveConstituent_of_geometricLemma` computes the Jacquet
  modules of `π` along the parabolics with Levi factor `M` by the geometric lemma. It then
  chooses the subrepresentation or the quotient by an argument by contradiction over all
  these parabolics, so it uses neither the comparison of `|χ|` with `1` on `A_M^{++}` nor
  contragredients.
- `maximalLeviSupercuspidalExponentTransfer_of_geometricLemma` passes from the parabolics
  with Levi factor `M` to all actual rational parabolics. This replaces Renard's use of the
  vanishing of the other proper standard Jacquet modules of the constituent.

Only the sufficiency direction of VII.1.2 is used, as in the source.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

# Renard VII.1.3: reducibility of inductions from supercuspidals of maximal Levis

Module `Langlands.Representation.Exponents.MaximalLeviSupercuspidalReducibilityProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`. The module proves the published
proposition `MaximalLeviSupercuspidalReducibilityStatement` (module
`Langlands.Representation.Exponents.MaximalLeviSupercuspidalReducibilityStatement`) by

```lean
theorem maximalLeviSupercuspidalReducibility :
    MaximalLeviSupercuspidalReducibilityStatement.{u, v}
```

The field universe `u` and the representation-carrier universe `v` are independent.

The source is David Renard, *Représentations des groupes réductifs p-adiques*, French
version of 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`: VII.1.3, Theorem and its proof
(printed pp.224–226, PDF pp.230–232).

## What is proved

Let `k : Type u` be a nonarchimedean local field (with `T2Space k`) and `G` a connected
reductive group over `k`. Give `G(k)` the point topology
`RationalPointFamily.pointTopology`, and assume it is locally compact and nonarchimedean.
Let `p : P ⟶ G` be an actual rational parabolic that is proper (`¬ IsIso p`) and maximal:
every factorization `j ≫ q = p` through a rational parabolic `q` has `j` or `q` an
isomorphism. Let `l : M ⟶ P` be a rational Levi subgroup and `r : U ⟶ P` a matching
geometric unipotent radical, with `subgroupMultiplication l r` an isomorphism, and give
`M(k)` the topology `leviPointTopology l hl`. Let `ρ : SmoothRep.{0,u,v} ℂ (rationalPoints M)`
be irreducible and supercuspidal: its normalized Jacquet module `jacquetFunctor` along every
proper actual rational parabolic of `M` is zero. Assume that the normalized induction
`(leviInductionFunctor p l r hp hr hl hmul).obj ρ` is not irreducible.

Then there are `g : rationalPoints G` and an automorphism `φ : M ≅ M` such that

- `φ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso g).hom` and `g ∉ pointImage (l ≫ p)`, so `g`
  normalizes the Levi and lies outside its image;
- some `ψ` in `Plancherel.unramifiedCharacters` of the rational norm characters of `M`
  takes only positive real values; and
- some linear equivalence `T : ρ ≃ₗ[ℂ] ρ` satisfies
  `T (ρ m x) = ψ(φ(m)) • ρ(φ(m)) (T x)` for all `m` and `x`, that is, `ρ^g ≃ ρψ`.

The theorem has no premises. The statement's binders, topologies, instances and universes
are used unchanged. For the meaning of the conclusion and its relation to Renard's
formulation ("`M = M'` and `ρ' = ρψ`"), see `MaximalLeviSupercuspidalReducibilityStatement.md`.

## Implemented proof

The proof is one term. The Library theorem `maximalLeviSupercuspidalReducibilityFromInputs`
(module `Langlands.Representation.Exponents.MaximalLeviSupercuspidalReducibilityFromInputsProof`)
proves `MaximalLeviSupercuspidalReducibilityFromInputsStatement.{u, v}`, an implication whose
conclusion is the target at the same universes and whose eleven premises are closed
statements. The proof applies it to the Library's proofs of these premises:

| # | Premise | Theorem | Module |
|---|---------|---------|--------|
| 1 | `ParabolicDynamicStatement.{u}` | `GroupScheme.parabolicDynamic` | `Langlands.GroupScheme.Absolute.ParabolicDynamicProof` |
| 2 | `RationalPointsIrreducibleAdmissibleStatement.{u, v}` | `CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, v}` | `Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof` |
| 3 | `RationalPointsIrreducibleAdmissibleStatement.{u, max u v}` | `CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, max u v}` | same |
| 4 | `ArbitraryParabolicQuotientCompactStatement.{u}` | `arbitraryParabolicQuotientCompact` | `Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof` |
| 5 | `RationalPointFamily.RationalReductiveUnimodularityStatement.{u}` | `RationalPointFamily.rationalReductiveUnimodularity` | `Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof` |
| 6 | `StandardCocharacterStatement.{u}` | `GroupScheme.standardCocharacter` | `Langlands.GroupScheme.Rational.StandardCocharacterProof` |
| 7 | `ParabolicRootPresentationExistenceStatement.{u}` | `GroupScheme.parabolicRootPresentationExistence` | `Langlands.GroupScheme.Rational.ParabolicRootPresentationProof` |
| 8 | `SupercuspidalUnitaryCentralCharacterUnitarizableStatement.{u, v}` | `supercuspidalUnitaryCentralCharacterUnitarizable` | `Langlands.Representation.Exponents.SupercuspidalUnitaryCentralCharacterUnitarizableProof` |
| 9 | `MaximalLeviSupercuspidalInductionEndomorphismStatement.{u, v}` | `maximalLeviSupercuspidalInductionEndomorphism` | `Langlands.Representation.Exponents.MaximalLeviSupercuspidalInductionEndomorphismProof` |
| 10 | `MaximalLeviSupercuspidalInductionHomStatement.{u, v}` | `maximalLeviSupercuspidalInductionHom` | `Langlands.Representation.Exponents.MaximalLeviSupercuspidalInductionHomProof` |
| 11 | `MaximalLeviSupercuspidalUnitarizableConstituentStatement.{u, v}` | `maximalLeviSupercuspidalUnitarizableConstituent` | `Langlands.Representation.Exponents.MaximalLeviUnitarizableConstituentProof` |

Theorem names without a prefix are in `Langlands.Aubert.General.RepresentedParabolic`; the
prefixes `GroupScheme`, `CuspidalSupport` and `RationalPointFamily` stand for
`Langlands.GroupScheme`, `Langlands.CuspidalSupport` and
`Langlands.Aubert.General.RationalPointFamily`. Each theorem in the table has no premises.
Premise 3 is premise 2 at the carrier universe `max u v` of the induced representations;
the universe-polymorphic `rationalPointsIrreducibleAdmissible` supplies both.

The content of the premises, with their literature locators, is listed in
`MaximalLeviSupercuspidalReducibilityFromInputsStatement.md`. In short: (1) parabolics are
dynamic subgroups of cocharacters (Milne 25.1); (2), (3) irreducible smooth representations
are admissible (Renard VI.2.2); (4) `P(F) \ G(F)` is compact; (5), (6) rational points of
connected reductive groups are unimodular, and standard cocharacters exist; (7) parabolics,
Levis and split components admit compatible root presentations (V.3.14–V.3.15); (8)
irreducible supercuspidals with a unitary central character are unitarizable (VI.2.1,
IV.3.2); (9), (10) the endomorphisms of `i_P^G ρ` and the morphisms between such inductions
(III.2.5, VI.5.3); (11) the Casselman-criterion step of VII.1.3: a reducible `i_P^G ρ` with
unitary central character, for `ρ` without one, has an irreducible unitarizable
subrepresentation or quotient (VII.1.2, VI.5.4, IV.3.2).

## How the reduction proves the target

As documented in `MaximalLeviSupercuspidalReducibilityFromInputsProof.md`,
`maximalLeviSupercuspidalReducibilityFromInputs` follows Renard's proof:

1. `maximalLeviSupercuspidalReducibility_of_unitary` (module
   `Langlands.Representation.Exponents.MaximalLeviTwistReduction`) reduces the target to its
   case where `i_P^G ρ` has a unitary central character, given the twist statement
   `MaximalLeviUnitaryCentralTwistStatement`. This is the first paragraph of Renard's proof:
   an unramified twist by a character of `G` (VI.8.5, III.2.11).
2. `maximalLeviUnitaryCentralTwist_of_parabolicDynamic` (module
   `Langlands.Representation.Exponents.MaximalLeviUnitaryCentralTwistReduction`) proves the
   twist statement from premise 1.
3. `maximalLeviSupercuspidalReducibilityUnitary_of_inputs` (module
   `Langlands.Representation.Exponents.MaximalLeviReducibilityUnitaryProof`) proves the
   unitary case from premises 2, 3, 8, 9, 10 and 11 and from admissibility,
   unitarizability, nonvanishing and hermitian duality of normalized induction. These four
   are `leviInductionAdmissible_of_quotientCompact` applied to premise 4,
   `leviInductionUnitarizable_of_inputs` and `leviInductionHermitianDuality_of_presentation`
   applied to premises 4 to 7, and `leviInductionNontrivial`, which has no hypotheses.

## Axioms

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

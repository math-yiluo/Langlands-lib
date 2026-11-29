# Reduction of the quintic case of type `E_8` to the quadratic and cubic cases and isotropic twists

Module: `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8QuinticIsotropicReduction`
(namespace `Langlands.GroupScheme`).

The module states `NumberFieldTotallyComplexTypeE8QuinticIsotropicReductionStatement` and
proves it (`numberFieldTotallyComplexTypeE8Quintic_of_isotropicTwistVanishing`). It also
proves `typeE8QuinticAnisotropicTwistVanishing_of_hasNoExtensionOfDegreeAtMostFour`,
`hasNoExtensionOfDegreeAtMostFour_solvableTwoThreeClosure` and
`typeE8QuinticAnisotropicTwistVanishing_solvableTwoThreeClosure`.

## Notation

Throughout, a *group of type `E_8`* over a field is an affine group scheme, locally of
finite type, simply connected and absolutely almost simple, with Tits index data whose
Cartan matrix is `CartanMatrix.E 8` in a numbering of the absolute simple roots; all the
statements below concern such groups which are moreover quasi-split. A *twist* of `G` by a
cocycle `ξ` on a Galois field cover is an affine group `H` over the same field with a family
of local isomorphisms from `G` on that cover (`LocalGroupIso G H`) whose discrepancy is `ξ`
through `AutomorphicAction.conjugation (𝟙 G)`.

- `NumberFieldTotallyComplexTypeE8QuinticStatement` and
  `NumberFieldTotallyComplexTypeE8QuadraticCubicStatement` (module
  `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8TowerInputs`): over a
  totally complex number field, every cocycle of a quasi-split group of type `E_8` on a
  Galois field cover of degree `5`, respectively of degree `2` or `3`, is trivial.
- `NumberFieldTotallyComplexTypeE8IsotropicTwistVanishingStatement` (module
  `Langlands.GroupScheme.Rational.TypeE8QuinticTwistCasesReduction`): over a totally complex
  number field, a cocycle `ξ` of a quasi-split group `G` of type `E_8` on a finite Galois
  field cover of any degree is trivial whenever a twist of `G` by `ξ` contains a closed copy
  of `𝔾_m`.
- `TypeE8QuinticAnisotropicTwistVanishing F` (same module), for a field `F`: a cocycle `ξ`
  of a quasi-split group `G` of type `E_8` over `F` on a Galois field cover of degree `5` is
  trivial whenever a twist of `G` by `ξ` is anisotropic.
- `HasNoExtensionOfDegreeAtMostFour F` (module
  `Langlands.GroupScheme.Rational.SmallAnisotropicInnerTypeA`): every finite field extension
  of `F` of degree at most `4` has degree `1`.
- `TypeAFourCocycleVanishing F` (module
  `Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTorusStatement`): every simply
  connected absolutely almost-simple group over `F` whose absolute simple roots are numbered
  by the Cartan matrix `A_4` has trivial cocycles on every finite Galois field cover.
- `solvableTwoThreeClosure : IntermediateField K (SeparableClosure K)` (module
  `Langlands.FieldTheory.SolvableTwoThreeClosure`): the compositum, inside the separable
  closure of `K`, of the finite solvable Galois extensions of `K` whose degrees have prime
  factors in `{2, 3}`.

## The statement

```lean
def NumberFieldTotallyComplexTypeE8QuinticIsotropicReductionStatement : Prop :=
  NumberFieldTotallyComplexTypeE8QuadraticCubicStatement.{u} →
    NumberFieldTotallyComplexTypeE8IsotropicTwistVanishingStatement.{u} →
    NumberFieldTotallyComplexTypeE8QuinticStatement.{u}
```

Suppose that over every totally complex number field the cocycles of quasi-split groups of
type `E_8` on Galois covers of degree `2` or `3` are trivial, and that over every totally
complex number field a cocycle of a quasi-split group of type `E_8` on a finite Galois cover
is trivial whenever its twist contains a closed copy of `𝔾_m`. Then over every totally
complex number field the cocycles of quasi-split groups of type `E_8` on Galois covers of
degree `5` are trivial.

The module does not prove the two hypotheses: the quadratic and cubic cases and the
vanishing for isotropic twists are assumptions of the statement.

## Mathematical origin

The statement is an auxiliary result of the formalization, not stated in a source in this
form. It is the proof of Theorem 6.29 for `p = 5` in Section 6.8 of Platonov–Rapinchuk,
*Algebraic Groups and Number Theory* (printed pp. 393–396; the theorem is due to
Chernousov), with the two ingredients which the book takes from elsewhere kept as
hypotheses. The book passes to the maximal solvable extension `E` of the totally complex
number field whose degree involves only the primes `2` and `3`, which is legitimate because
the theorem is known for `p = 2` and `p = 3` (printed pp. 386–387); this is the first
hypothesis. Over `E` a form of `E_8` split by a cyclic extension of degree `5` is either
isotropic, a case which the book settles by Proposition 6.22 and the vanishing of the
cohomology of simply connected groups of smaller rank, or anisotropic, a case which the book
settles by Theorem 6.30 and Propositions 6.19 and 6.25. The second hypothesis is the
isotropic case, stated over number fields rather than over `E`: the module
`Langlands.GroupScheme.Rational.TypeE8QuinticTwistCasesReduction` shows that a closed copy of
`𝔾_m` in the twist over `E` is already defined over a finite stage of `E`, a totally complex
number field. The anisotropic case is proved here.

## Proof

1. *Anisotropic twists over a field without small extensions*
   (`typeE8QuinticAnisotropicTwistVanishing_of_hasNoExtensionOfDegreeAtMostFour`). Let `F`
   be a field of characteristic zero with `HasNoExtensionOfDegreeAtMostFour F` and
   `TypeAFourCocycleVanishing F`. Let `G` be a quasi-split group of type `E_8` over `F`,
   `ξ` a cocycle on a Galois cover `Spec L → Spec F` of degree `5` and `H` an anisotropic
   twist of `G` by `ξ`. By
   `typeE8QuinticAnisotropicTwistTorus_of_hasNoExtensionOfDegreeAtMostFour` (module
   `Langlands.GroupScheme.Rational.TypeE8QuinticNoSmallExtension`) the group `H` has a
   maximal torus which is anisotropic over `F` and split over `L`. By
   `typeE8QuinticTwistTorusVanishing` (module
   `Langlands.GroupScheme.Rational.TypeE8QuinticTwistTorusVanishing`), which applies
   Propositions 6.19 and 6.25 of the book and uses the vanishing for type `A_4`, the
   existence of such a torus makes `ξ` trivial. Hence
   `TypeE8QuinticAnisotropicTwistVanishing F`.

2. *The compositum* (`hasNoExtensionOfDegreeAtMostFour_solvableTwoThreeClosure`,
   `typeE8QuinticAnisotropicTwistVanishing_solvableTwoThreeClosure`). Let `K` be a field of
   characteristic zero and `C` its `solvableTwoThreeClosure`. A finite extension of `C` of
   degree at most `4` has degree `1`
   (`Langlands.FieldTheory.solvableTwoThreeClosure_finrank_eq_one_of_le_four`), which is
   `HasNoExtensionOfDegreeAtMostFour C`. If `K` is a totally complex number field, then
   `TypeAFourCocycleVanishing C` holds (`typeAFourCocycleVanishing_solvableTwoThreeClosure`,
   module `Langlands.GroupScheme.Rational.SolvableTwoThreeTypeAFourVanishing`). Step 1 gives
   `TypeE8QuinticAnisotropicTwistVanishing C`.

3. *Conclusion* (`numberFieldTotallyComplexTypeE8Quintic_of_isotropicTwistVanishing`). The
   theorem `typeE8QuinticVanishingAfterSolvableTwoThreeBaseChange_of_twistCases` (module
   `Langlands.GroupScheme.Rational.TypeE8QuinticTwistCasesReduction`) derives
   `TypeE8QuinticVanishingAfterSolvableTwoThreeBaseChangeStatement`, the triviality of the
   scalar extension to `C` of every quintic cocycle over `K`, from the vanishing for
   isotropic twists over totally complex number fields and from
   `TypeE8QuinticAnisotropicTwistVanishing C` for the compositum `C` of every totally
   complex number field; the latter is step 2. The theorem
   `numberFieldTotallyComplexTypeE8Quintic_of_solvableTwoThreeBaseChange` (module
   `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8QuinticReduction`) then
   descends the triviality from `C` to `K` through a finite solvable tower of extensions of
   degrees `2` and `3`, using the quadratic and cubic cases.

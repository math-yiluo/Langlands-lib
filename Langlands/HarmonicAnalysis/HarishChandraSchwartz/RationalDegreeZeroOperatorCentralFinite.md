# Proposition VIII.4.1 from a degree-zero operator alone

Source: J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
DOI [10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082), literature ID
`waldspurger-2003-plancherel`. Relevant passages: Proposition VIII.4.1 and its proof, printed
pp. 327–330 (PDF pp. 93–96); the operator `f ↦ °f` of VIII.2, printed pp. 321–322
(PDF pp. 87–88); Corollary VIII.3.2, printed pp. 326–327 (PDF pp. 92–93).

The provenance of this module is **derived**. It contains no new analysis. The module
`RationalCuspidalUnitAssembly` proves both conclusions of Proposition VIII.4.1 for one group
from an operator with the degree-zero laws and four closed statements. Each of the four is
proved in the Library; this module applies those proofs, so that the operator is the only
premise left. It names one proposition, `RationalDegreeZeroOperatorCentralFiniteStatement`,
and proves it (`rationalDegreeZeroOperatorCentralFinite`).

## What the source does

In the proof of VIII.4.1 Waldspurger applies the operator `f ↦ °f` of VIII.2 to `e = 1_H`.
From Lemma VIII.2.1, the translation relation, Remark VIII.2.2 and Lemma VIII.2.3 he obtains a
reproducing kernel for the central level image, and from Corollary VIII.3.2 the finiteness of
its diagonal integral; the image is then finite dimensional (pp. 328–330). In the source the
operator exists for `G` because Theorems VIII.1.1 and VIII.1.2 are assumed for all groups of
strictly smaller semisimple rank (p. 321). The Library records the properties of the operator
that this proof uses as the predicate `IsRationalDegreeZeroOperator` (module
`RationalCuspidalUnitKernel`): the range, translation, conjugation, check, unitary-twist and
left-convolution laws.

## Setting

The field `F` is any nonarchimedean local field with finite residue field, in any
characteristic, in an arbitrary universe `u`. The group `G` is any affine, locally finite type,
connected reductive group scheme over `F`, with no split or quasi-split assumption and
including relative rank zero. The structural data are those of
`RationalCuspidalCentralProjectionFiniteStatement` (module `RationalCuspidalCentralStatements`):
a maximal split torus `i`, a generic cocharacter `ν`, a compact open subgroup `K` in an Iwasawa
pair with the minimal standard parabolic, a closed matrix representation `ρ`, a split
component `s` with `A_G(F) = (rationalPoints.map s).range`, a Haar measure `muA` on `A_G(F)`,
a continuous unitary character `χ` of `A_G(F)` and a compact open subgroup `H`.

## Declarations

* `IsRationalDegreeZeroOperator.centralProjectionFinite`: for one group with these data, a
  Haar measure `μG` on `G(F)` and a complex-linear operator `P` on
  `RationalSchwartzSpace hKc hPK ρ` with `IsRationalDegreeZeroOperator hKc hPK ρ μG P`, the
  carrier of `rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H.toSubgroup` equals
  `rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H.toSubgroup`, and the span is finite
  dimensional over `ℂ`. Proof: the theorem
  `IsRationalDegreeZeroOperator.centralLevelSpan_eq_image_and_finiteDimensional` of
  `RationalCuspidalUnitAssembly`, applied to the four proofs listed below.
* `RationalDegreeZeroOperatorCentralFiniteStatement` (entry declaration, a closed
  proposition): for every structural choice up to the closed matrix representation, if there
  exist a Haar measure `μG` and an operator `P` with the degree-zero laws for `μG`, then both
  conclusions hold for every split component, central Haar measure, continuous unitary
  character and compact open subgroup. The existence premise concerns the one group and the
  one choice of `i`, `ν`, `K`, `ρ` at which the conclusion is drawn; its conclusion is the body
  of `RationalCuspidalCentralProjectionFiniteStatement` at that choice.
* `rationalDegreeZeroOperatorCentralFinite`: proof of that proposition, by choosing `μG` and
  `P` and applying `IsRationalDegreeZeroOperator.centralProjectionFinite`.
* `RationalDegreeZeroOperatorExistenceStatement.rationalCuspidalCentralProjectionFinite`: the
  proposition `RationalDegreeZeroOperatorExistenceStatement` (module
  `RationalCuspidalUnitAssembly`), which asserts the existence of `μG` and `P` at every
  structural choice, implies `RationalCuspidalCentralProjectionFiniteStatement`. Proof: the
  previous theorem at each choice.

## The four statements used

| Statement | Proof used | Module of the proof |
| --- | --- | --- |
| `RationalSplitCenterHeightStatement` (split-centre heights) | `rationalSplitCenterHeight` | `RationalSplitCenterHeightProof` |
| `RationalXiSquareIntegrableStatement` (Lemma II.1.5) | `rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound` | `RationalXiSquareIntegrableOfUpperBound`, `RationalXiUpperBoundProof` |
| `CuspidalSupport.RationalSpecialVertexCompactInputsStatement` | `CuspidalSupport.rationalSpecialVertexCompactInputs_of_jointBasis` at `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence` | `RationalCuspidalInertiaDecompositionReduction`, `JointBasisProof` |
| `RationalCuspidalConjugationIntegrabilityStatement` (Corollary VIII.3.2) | `rationalCuspidalConjugationIntegrability` | `RationalCuspidalConjugationIntegrabilityProof` |

## What this module does not contain

This module does not construct an operator with the degree-zero laws and does not prove
`RationalDegreeZeroOperatorExistenceStatement` or
`RationalCuspidalCentralProjectionFiniteStatement`. The degree-zero laws of the operator
`rationalSemistandardDegreeZero` of VIII.2 are derived, under the premises of Lemma VIII.2.1,
Remark VIII.2.2 and Lemma VIII.2.3 for that operator, in the module
`RationalSemistandardDegreeZeroCentralFinite`.

## The rank recursion

`RationalDegreeZeroOperatorCentralFiniteStatement` is a statement about each group
separately: its premise is an operator on the Schwartz space of the same group at the same
structural data, and no premise mentions another group, finiteness or reconstruction at the
same rank, `RationalCuspidalCentralProjectionFiniteStatement` or a dimension bound. In an
induction on the relative semisimple rank it gives Proposition VIII.4.1 for `G` as soon as
the operator of VIII.2 with its laws has been obtained for `G`.

## Dependencies

This module imports `RationalCuspidalUnitAssembly`, `RationalSplitCenterHeightProof`,
`RationalXiUpperBoundProof`, `RationalXiSquareIntegrableOfUpperBound`,
`RationalCuspidalConjugationIntegrabilityProof` and
`Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionReduction`.

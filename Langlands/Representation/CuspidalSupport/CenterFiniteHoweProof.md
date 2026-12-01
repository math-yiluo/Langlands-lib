# The centre form of Howe's theorem: proof

Module `Langlands.Representation.CuspidalSupport.CenterFiniteHoweProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

`centerFiniteHowe` proves `CenterFiniteHoweStatement`, the theorem of Renard
VI.10.8. For a smooth representation of `G(F)`, where `G` is a connected reductive
group over a nonarchimedean local field `F`, any two of the three properties

- finitely generated over `ℂ[G(F)]`,
- admissible,
- `ℨ(G)`-finite,

imply the third, and then the representation has finite length. The theorem has no
premise.

## The Bernstein decomposition used

The private theorem `bernsteinDecomposition_max` gives the decomposition conjunct of
Renard VI.7.2, `BernsteinDecompositionStatement`, at carrier universe `max uF uV`,
by one application of `bernsteinDecompositionStatement_of_inputs` to the proved
theorems `leviSupercuspidalInductionAssociation` (represented VI.5.4),
`leviInductionNoSupercuspidalSubquotient` (represented VI.5.2),
`rationalCuspidalInertiaProductDecomposition` (the refined decomposition of VI.3.5)
and `rationalWholeCuspidalCategoryDecomposition` (the two-factor decomposition of
VI.3.5, used for the two last arguments), all at carrier universe `max uF uV`.

## Main step

`centerFiniteHowe` applies `centerFiniteHowe_of_inputs` (module
`CenterFiniteHoweReduction`) to four inputs:

1. Howe's finite-length theorem VI.6.3,
   `SmoothRep.rationalPointsFinitelyGeneratedAdmissibleFiniteLength`;
2. the VI.10.7 Theorem at universes `uF, uV`, as
   `finiteTypeCenterAdmissible_of_inputs` (module
   `FiniteTypeCenterAdmissibleReduction`) applied to the decomposition and to the
   induced progenerator theorem `bernsteinInducedProgeneratorTheorem` of VI.10.1;
3. the VI.10.7 Proposition at universes `uF, uV`, as
   `finiteTypeComponentCharacterization_of_inputs` (module
   `FiniteTypeComponentCharacterizationReduction`) applied to the VI.10.7 Theorem
   at carrier universe `max uF uV` (again from
   `finiteTypeCenterAdmissible_of_inputs`, with the progenerator theorem at that
   universe) and to the decomposition;
4. the central idempotents of VI.7.4 at carrier universe `max uF uV`, as
   `bernsteinCentralIdempotent_of_decomposition` applied to the decomposition.

The reductions ask for the decomposition at `max uF (max uF uV)`, the same universe
level as `max uF uV`. The proofs of the two VI.10.7 reductions are described on the
Markdown pages of their modules, and the combination of the four inputs on the page
of `CenterFiniteHoweReduction`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version
dated 9 July 2026, VI.10.8, Theorem (printed p. 217, PDF p. 223), with VI.3.5,
VI.5.2, VI.5.4, VI.6.3, VI.7.2, VI.7.4, VI.10.1 and VI.10.7 for the inputs.

# The tame local Fourier theorem from its geometric inputs

## Statement

`LocalFourierTameVanishingAssemblyStatement` is the implication from six
statements published in the Library to `LocalFourierTameVanishingStatement`
(module `LocalTameFourier`), the tame case of Laumon (1987), Théorème
(2.4.3)(i) b), (ii) b) and (iii) b), proved in (2.5.1)–(2.5.3.1), printed
pp. 165–167. The six hypotheses are:

- `LocalFourierExactStatement` (module `LocalFourierComparison`): exactness
  of the local transforms, used in (2.5.1);
- `LocalFourierConcentrationStatement` (module `LocalFourierComparison`),
  Proposition (2.4.2.2), printed p. 163: the local vanishing cycles of the
  unshifted local kernel are supported at the closed pair and concentrated in
  degree one, and their degree-one stalk has a continuous finite model
  (`IsLocalFourierConcentrated`);
- `TameLocalFourierConstantExtensionStatement` (module
  `LocalTameFourierReduction`): tame local Fourier stalks are preserved by a
  finite extension of the constants, (2.5.2);
- `LocalFourierTameCharacterStatement` (module `LocalTameFourier`): the local
  transforms of the trivial character and of nontrivial Kummer characters,
  (2.5.3.1);
- `TraitSpecializationTriangleStatement` (module `TraitSpecialization`): the
  specialization triangle of the henselian end trait. The clause used here is
  the equivariant generic-fibre comparison (`IsTraitGenericFibreComparison`):
  for every bounded constructible complex `D` on the punctured end, the map
  from the geometric generic fibre of `D` to the stalk at the closed point of
  the identity-chart nearby cycles of the zero extension of `D` is an
  isomorphism, and it intertwines the two actions of the Galois group of the
  end field;
- `LocalFourierBaseLineTensorStatement` (module `LocalFourierBaseChange`): in
  every phase, the local transforms commute with tensoring by the line of an
  unramified character pulled back from the constants, and the comparison of
  stalks multiplies the arithmetic action by that character.

`localFourierTameVanishingAssembly` proves the implication. All further inputs
of the dévissage are proved in the Library and are not hypotheses.

## Proof

The proof composes published results.

- `tameLocalFourierLineReduction` (module `LocalTameFourierLineReduction`)
  gives `TameLocalFourierLineStatement`, the rank-one case, from
  `tameLisseLineDecomposition` (module `TameLisseLineDecomposition`), the
  character formulas, the reference stalks and the tame base-line tensor
  compatibility. The reference stalks come from
  `localTameFourierReferenceStalks` (module
  `LocalTameFourierReferenceStalks`). It extracts the equivariant generic-fibre
  comparison from `TraitSpecializationTriangleStatement` and applies it to the
  constant line, the Tate twist `(-1)` and the Kummer–Gauss complexes, whose
  pullbacks to the tame end are isomorphic to the unit. The tame tensor
  compatibility comes from
  `LocalFourierBaseLineTensorStatement` by `localTameFourierBaseLineTensor`
  (module `LocalTameFourierBaseLineTensor`).
- `tameLocalFourierReduction` (module `LocalTameFourierExactness`) then gives
  the theorem from exactness, concentration,
  `tameLisseLineAfterConstantExtension` (module `TameLineSubobject`), the
  constant-extension input and the rank-one case.

# The fixed-coset assertion of Waldspurger's Lemma 5.7(i)

The module `Langlands.Endoscopy.Weighted.IntegralFixedCosetProof` assembles the proof of
`IntegralFixedCosetStatement` (module [`IntegralFixedCoset`](IntegralFixedCoset.md)), the assertion
of Waldspurger, *L'endoscopie tordue n'est pas si tordue: intégrales orbitales*, Lemma 5.7(i):
over a non-archimedean local field `F` of characteristic zero, if `x⁻¹ α(x)` lies in the
hyperspecial subgroup `K` then `x ∈ D(F) K`. It adds no definitions and no axioms.

## Declarations

- `integralFixedCoset_of_regularCocharacter`: the assertion follows from
  `HenselianFixedCosetRegularCocharacterStatement`, the regular-cocharacter case over a strictly
  Henselian ring (module [`HenselianFixedCoset`](HenselianFixedCoset.md)).
- `integralFixedCoset : IntegralFixedCosetStatement`: the assertion itself.

## Proof

`integralFixedCoset` applies `integralFixedCoset_of_regularCocharacter` to the
regular-cocharacter case. That case is
`henselianFixedCosetRegularCocharacterReduction : HenselianFixedCosetRegularCocharacterReductionStatement`
(module [`HenselianRegularCocharacterReductionProof`](HenselianRegularCocharacterReductionProof.md)),
which derives it from Steinberg's centralizer theorem `FixedTorusCentralizerStatement`, applied to
`fixedTorusCentralizer` (module [`FixedTorusCentralizerProof`](FixedTorusCentralizerProof.md)).

`integralFixedCoset_of_regularCocharacter` composes the following theorems.

1. `integralFixedCosetDescent : IntegralFixedCosetDescentStatement` (module
   [`IntegralFixedCosetDescentProof`](IntegralFixedCosetDescentProof.md)) descends the assertion
   to `F` from the same assertion over the completed maximal unramified extension
   (`IntegralFixedCosetCompletedStatement`).
2. `integralFixedCosetCompleted_of_henselian` (module
   [`IntegralFixedCosetCompletedProof`](IntegralFixedCosetCompletedProof.md)) proves the assertion
   over the completed maximal unramified extension from `HenselianFixedCosetStatement`, the
   assertion over a strictly Henselian Noetherian valuation ring.
3. `henselianFixedCosetReduction : HenselianFixedCosetReductionStatement` (module
   [`HenselianFixedCosetReduction`](HenselianFixedCosetReduction.md)) proves
   `HenselianFixedCosetStatement` from four ingredients:
   - integrality of limits, `GroupScheme.Dynamic.integralLimit` (module
     [`IntegralLimit`](../../GroupScheme/Dynamic/IntegralLimit.md));
   - the regular-cocharacter case, the hypothesis of
     `integralFixedCoset_of_regularCocharacter`;
   - the torus case, `henselianFixedCosetTorus` (module
     [`HenselianFixedCosetTorus`](HenselianFixedCosetTorus.md));
   - the unipotent case, `henselianFixedCosetUnipotent` (module
     [`HenselianFixedCosetUnipotent`](HenselianFixedCosetUnipotent.md)).

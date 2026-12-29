# Geometric comparison with a single added finite place

`ArchimedeanIntervals.compare_of_addedPlaces` gives a criterion for the
simultaneous unipotent comparison and both elliptic assertions of Arthur,
*A stable trace formula I*, §7, Global Theorem 1. It combines the central
reduction and trace argument of *A stable trace formula III*, §§2 and 9,
with a return from an enlarged set at the archimedean level. It uses
universe zero for the number field, the transfer representatives and the
matrix models, as in `UnipotentBlockPositions` and `UnipotentPositionWeights`.

## The two calculations at the added place

`IdentityAuxiliaries.AddedPlace` fixes a single set of orbit positions
and changes of stable blocks for the current case and its direct
auxiliaries. Two comparisons refer to the very same positions.

* On a spanning set of tests take matched tests with common lifts at each
  reference index as specified by `OrbitPositions.Blocks.common`. Outside
  the classified product positions require ramified vanishing of the added
  integral or vanishing of the old factor. Outside the classified flag
  positions require the added stable integral or the old factor to vanish.
  `Blocks.columns` converts these tests into the column identities.
* For each class of the resulting geometry supply the singleton model of
  `OnePlaceExtensionClasses` and its stable rows. This uses the ordinary
  class, normalized transfer factor and weighted orbital identifications,
  the matrix orbit and centre data for the individual extensions and the
  stable comparison at representatives with matching of the recursive
  inputs. `StableRows.classes` constructs the extension comparison.

`IdentityFamily.AddedPlaces` requires such data for each original identity
case on a cofinite set of places, whenever the case and its direct
auxiliaries meet their own readiness conditions. The cofinite set may vary
with the case. `allMatching` obtains proper transfer matching at the full
and Levi enlargements from membership in the resolved coefficient system.
The original matching and `transferRows` supply the test laws. Both
calculations can therefore be applied together in `classes_of_addedPlaces`
to produce `HasClasses`.

## Scope of the conclusion

The inputs are the initial coefficient hypotheses and a resolved system,
`CentralActions` and the per-case character, regular basis, transfer and
quotient data of `RecursiveCentralSources`. These include bounded origins
and the noncentral comparison of STF II, Proposition 2.1. The independent
expansions, local conclusions and discrete data of `FiniteExpansions` are
only required at levels containing a finite place. The raw families,
archimedean intervals and the added-place data above enter the return.
The raw lifts, restriction, conjugacy measure, induced measure and
interpolation statements are explicit premises.

`CaseInputs.shifts` derives source transport and supplies the Hecke
realization used by the intervals. Applying `simultaneous_of_shifts` with
the resulting `HasClasses` proves existence and uniqueness of the solution
and unipotent and elliptic comparison at **every original setting** of
every solution. This uses the common good place and the coefficient
return of `UnipotentIdentityComparison`. Independence of the evaluations
on admissible tests is used at levels containing a finite place only.

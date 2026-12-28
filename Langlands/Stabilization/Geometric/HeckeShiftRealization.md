# Realizing the simultaneous solution with central shifts

This is a sufficient criterion for applying `SimultaneousGeometricComparison`
to the coefficient recursion in Arthur, *A stable trace formula I*, §§2, 7,
10, and the comparisons of *A stable trace formula III*, §§2 and 9. It
separates the inputs needed at every place set from those used only for
sets containing a finite place.

## All place sets

Fix a resolved coefficient system and a single family of shifts compatible
with its recursion as in `EllipticShiftRecursion`. For each case in the
range, `ShiftInputs` specifies Hecke tests, the full centre, triviality of
the character on the bounded central data outside the level, and the
regular normalization and stable basis in the quasi-split case. It also
requires realization of the central translations by the shifts, the
orbital and proper source compatibilities of `CentralEllipticPreimages`,
proper transfer matching, and `Descent.QuotientInputs`.

The last condition presents the auxiliary torus as the kernel of one
central extension. Its two hypotheses use the same extension. These are
bounded origins for the ordinary central semisimple classes in the
admissible extended elliptic range, and the noncentral comparison of
Arthur, *A stable trace formula II*, Proposition 2.1.

`families_eq` identifies the coefficients of a case with those of the
resolved solution at its underlying setting. Thus the shifts supply a
normalized Jordan translation and covariance for that very family.
`ShiftInputs.inputs` uses `CentralShiftDescent` to obtain both descent
laws. This includes the extended coefficients outside the stable subset.

## Place sets containing a finite place

`FiniteExpansions` takes the invariant Levi formula, global parts for
nonzero orbital images, target admissibility for nonzero elliptic images,
the geometric trace and its Levi expansion, the expansion and local
inputs of `AdmissibleTraceConstruction`, and the discrete spectral data.
`FiniteExpansions.traceInputs` obtains both forward translation laws from
the same source compatibilities and normalization used for descent.
`shiftRealization` then uses `SimultaneousHeckeTrace` for the Hecke systems
and admissible trace witnesses.

## Simultaneous conclusion

`ArchimedeanIntervals.simultaneous_of_shifts` applies the simultaneous
comparison with these systems. It retains the hypotheses on the initial
coefficient inputs, raw lifts, restriction, conjugacy and induced measures,
interpolation, the archimedean intervals and the classes for the resulting
identity family. Under these hypotheses there is a unique solution and
every solution satisfies both unipotent and elliptic comparison at each
original setting. The finite-place expansions are used only at the levels
where they were supplied. At an archimedean set the proof uses the return
from a common good place in `SimultaneousGeometricComparison`.

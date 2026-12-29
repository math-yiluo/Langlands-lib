# Vanishing tests for stable flags

Arthur, *A stable trace formula I*, §8, pp. 104–106, defines the stable
weighted integral recursively from (8.1) by subtracting the proper terms
of (8.2). This module derives necessary conditions for a nonzero summand
on the flag side of the comparison in Lemma 10.2, pp. 133–134.

## An ordinary term at some depth

`OrdinarySupport` records a finite path in the recursive definition. Every
pair on it is quasisplit and unramified in the sense of the Levi system.
Each step follows a proper extension with nonzero coefficient. At the end
the ordinary transferred integral of the stable label is nonzero. The path
may have length zero. In `ordinarySupport_of_ne` induction on dimension
constructs such a path. If the first ordinary value vanishes, the correction
sum is nonzero, so one of its terms permits the induction step.

`ParameterSupport` uses a specified bounded row for the first ordinary
value. Here a nonzero product of a transfer factor and an orbital integral
in the finite support suffices for the first alternative. The second
alternative accounts for the proper corrections as above. These conditions
allow cancellation. In particular a nonzero stable weighted integral gives
no assertion here about the unweighted value at the unit.

## Checking the complement of the group positions

`StableLevel.NoSupport` checks the full group on the actual row at the unit
using `transferredIntegral_unit`. For a proper Levi it requires a system of
parameters realizing the stable integrals. The index either has no parameter
or its parameter fails `ParameterSupport`. Unfolding `StableParameters.integral`
and applying `parameterSupport_of_ne` proves vanishing. `NoFlagSupport`
applies this test on the base or on the indicated auxiliary.

There is also an arithmetic test. For a flag compared by `FlagRow` to
`ArithmeticRow.targetEntry`, the flag integral equals the stable function
at that extension. A nonzero integral entails `OrdinarySupport`, hence the
target is unramified. The Levi system's `target_ramified` and the singleton
model's characterization of ramification then show that the Levi datum is
unramified at the new finite place. `OrbitPositions.offFlag` gives the zero
integral needed outside the range of the group positions if each such flag
passes the direct test or has a comparison to an extension of a ramified
datum. The classification and these checks are hypotheses.

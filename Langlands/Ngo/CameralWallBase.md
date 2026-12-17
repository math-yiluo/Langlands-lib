# Changing test algebra structures along a toral lift

`localLift_of_toral` reformulates the required extension property at a
specified map from the toral algebra to a ring \(C\). For a map from
\(C\) into a test algebra \(B\), and an injection \(B\to U\) inverting
the discriminant, restrict the resulting toral lifts to the invariant
ring. These give exactly the original algebra structures, by the defining
commutation of the two algebra maps. `CanLift` expresses the extension
for that one injection. Its transport across equality of algebra structures
lets one use the tests in `IsComparison` directly.

`eval_map` checks compatibility of the character values with change of
coefficients in these tests. On a pure tensor this is preservation of
multiplication by the coefficient map, and the equality extends by addition.

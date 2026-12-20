# Weak existence from an orbitally matching supercusp pair

`KPTraceCoverData.HasOrbitalCuspWitness` singles out the input to
`HasDetectingLocalPair` at the supercusp place $a$. It requires a distinct
auxiliary place $b$ and one irreducible admissible model of the ordinary
component at $a$. For arbitrary Haar measures on the two centres the model
must admit compact tests with nonzero ordinary trace, the two supercusp
conditions and orbital matching after central averaging. No elliptic support
condition is imposed at $a$. The lemma `HasOrbitalCuspWitness.localPair`
transports the witness to another irreducible admissible model by uniqueness
of the local component and invariance of the trace distribution.

`IsDetectingTensor.exists_weakLift` uses a detecting tensor on a finite set
$Y$ containing $a$. It extends the empty discrete family to a sector expansion
and realizes both tests by product cuts. Source detection factors the ordinary
trace as a nonzero constant times the nonzero local traces over $Y$.
`isolatedTrace` uses pointwise matching only on $Y\setminus\{a\}$, with
orbital matching at $a$ and spherical transfer in the tail. The resulting
nonzero sum over the cover spectrum supplies a discrete genuine representation
in the prescribed central sector matching the source off $Y$.

`exists_weakLift_of_orbitalCusp` applies this argument in rank at least two
over a totally complex number field. It assumes a cuspidal source trivial on
the split centre and spherical at infinity, irreducible metic local components,
a compatible pair of central characters with the prescribed source character,
fixed-centre local targets, the witness at $a$ and an auxiliary discrete
series component at $b$. It uses a finite nonzero invariant quotient measure
and compatible bicontinuous identifications of completions. The archimedean
construction gives one detecting pair and suitable measures. The proof takes
$Y$ large enough for source detection, tame targets and outside units, with
both designated places included. `detectingLocalPair_of_ne` fills every
other finite factor, imposing elliptic support at $b$, and
`HasOutsideUnits.exists_detectingTensor` assembles the tensor. The conclusion
is `IsWeakFixedCentreLift`, which requires local matching at all but finitely
many places. This argument neither constructs the supercusp witness nor proves
uniqueness or matching at the exceptional places.

`IsDetectingTensor.exists_weakLift_on` retains the nonzero sector weight of the summand given by `exists_lift_of_outside_sum`. At any prescribed place where the averaged covered factor satisfies `IsLiftCoefficient`, `IsLiftCoefficient.lift` gives the local conclusion for this same summand. Compact support and local constancy of the test come from the tensor and its covered regularity. Taking the prescribed set empty recovers `IsDetectingTensor.exists_weakLift`.

`exists_weakLiftOn_of_pairs` takes detecting pairs at all finite places with the additional coefficient condition on a given finite set. It chooses the set of places used for detection large enough to include that set and both distinguished places. `HasOutsideUnits.exists_detectingTensor_with` preserves the coefficient condition there. The result is `IsWeakFixedCentreLiftOn`. This argument requires the indicated local pairs for the chosen set. In `exists_weakLift_of_orbitalCusp` the prescribed set is empty.

`IsDetectingTensor.exists_weakLift_elliptic` takes a second finite set
$Z_0$ where the averaged covered factors satisfy `IsEllipticPowerFactor`.
For the very same nonzero term as in the lifting argument,
`IsEllipticPowerFactor.starComponent` gives `HasEllipticStarComponent`
at each of these places. Taking $Z_0$ empty gives the assertion about
lifting alone.

`exists_weakLiftElliptic_of_pairs` imposes both conditions on the local
pairs and selects $Y$ containing both prescribed sets. Tensor assembly
retains the conjunction of the two local implications. Thus a single
weak lift matches at every member of $Y_0$ and has a nonzero character
value at a normalized star lift over a regular elliptic power at every
member of $Z_0$. The latter conclusion concerns character values only.

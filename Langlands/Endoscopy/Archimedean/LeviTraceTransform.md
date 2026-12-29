# Entire continuation of the trace transform for one twisted Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.4, p. 433, defines the transform by traces of induced representations. This module isolates the passage from its values on the imaginary axis to a linear map into the Paley–Wiener space of a single Levi. It uses the estimates of IV.1.3 and the finite support question of IV.3.4 (1), p. 461.

Use a Hausdorff linear real reductive group of inner type, a topological twisted space with a chosen point, a continuous unitary character and a Borel Haar measure. Fix a `LeviSection` with full Levi of inner type and twisted parabolic map `ι`, a height on the twisted Levi, and an elliptic realization for each chosen representative. For a test $f$ and a family $F$ of functions of the complex parameter, `LeviSection.TraceValues` requires $F_j(t)=D(f)$ for every imaginary $t$ and every `IsInducedCharacter` $D$ at $(j,t)$. The latter condition on $D$ refers to the actual induced operators. `LeviInducedCharacterStatement` gives existence and uniqueness of such a $D$.

`LeviTraceTransformStatement` allows any nonnegative size function on the normalized parameters. With the resulting `PW.Data` it gives two conclusions.

1. There exists a unique complex linear map into the Paley–Wiener space with these trace values if and only if each test separately admits a family with these values satisfying `OnAxis` at some positive radius. The radius may depend on the test. `OnAxis` includes entireness, individual estimates on the whole complex space and uniform estimates on the imaginary axis.
2. For a finite set of left compact types there is a finite set of indices outside which every entire continuation is identically zero for all tests in the corresponding sum of left isotypic spaces. This conclusion needs no growth estimates.

The first assertion follows by the equivalence of the two growth conditions and uniqueness of entire continuation applied to sums and scalar multiples. The second follows by applying the same uniqueness to the finite support bound for the induced characters. This criterion leaves the proof of the estimates for particular groups and continuity on the invariant quotient separate.

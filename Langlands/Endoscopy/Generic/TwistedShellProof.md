# Shell descent for the twisted trace

`twistedShell` first uses the intertwining identity through `twistedDifferences_le_ker` and takes powers of the contracting scalar as the sequence in `twistedLocalHowe`. It remains to prove local Fourier bounds for a distribution extending the descended trace in Fourier coordinates, assuming lattice invariance for its dilates by the squared powers.

The cone is closed by continuity of the invariant and the Hausdorff hypothesis on its target. Use the same compact open lattice for the compact neighborhood of zero and for translation invariance in `shellDescent`.

* For conic vanishing, `twistedCoordinates` constructs both product and twisted charts by halving the moving coordinate. Its strict derivative estimate gives `twistedMixed`. The squared powers tend to zero, so `twistedConic` applies to the given Fourier extension.
* For the shell averages, take the contracting element at each point of the cone on the shell. For each lattice vector the commutator lift gives an orbit direction by `exponentialDirection`. Now `tangentAverage` supplies the averages.

The resulting local bounds apply to every extension in the criterion, which yields coefficients common to all normalized first factors.

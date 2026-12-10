# Characteristic ideals for the weighted cutoff and the Vandermonde

`unitaryLieRegularPositiveTraceAngles` is the open set of real angle vectors
with pairwise distinct coordinates within each factor, whose imaginary
diagonals give negative-trace covectors in `unitaryLiePositiveDualCone`.

Suppose the source chamber contains an angle in `unitaryLiePositiveAngles`.
Then `unitaryCartanCharacteristicIdeal_le_cutoffAnnihilator` shows that
every polynomial in the Cartan characteristic ideal annihilates the
germ of `unitaryWeightedCutoffTrace` at each angle in this open set.
It applies the open-set germ lemma to the pointwise equations for the
nonleading characteristic coefficient symbols.

`unitaryCartanCharacteristicIdeal_le_vandermondeAnnihilator` gives the
same ideal equations for `unitaryLieVandermonde` at every regular angle.
The Vandermonde is the weighted Cartan restriction of the constant
ambient function \(1\). The iterated trace Laplacian commutator evaluates
to a sum of derivatives of positive order of that function, hence to
zero. The radial intertwining identity gives the pointwise Cartan
equations, which imply the ideal equations for germs on the regular
locus.

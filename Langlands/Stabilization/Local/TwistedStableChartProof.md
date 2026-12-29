# Character projection and compact reconstruction

`twistedStableChart` proves `TwistedStableChartStatement`. Every element
of the averaging center projects to the identity. Consequently a scalar
cutoff in the projected height comes out of the central integral.
Subtract from the projected cut test the projection of the original
test multiplied by the cutoff value at the chosen height. This difference
vanishes on the entire fibre, so `twistedStableHeight` makes its stable
orbital evaluation zero. This proves the height law of the orbital chart.

By construction two compact upper tests have equal orbital values if
and only if their projections have equal stable orbital values. Factoring
the projection through the joint kernel gives an injection of quotients.
Surjectivity on tests gives surjectivity on classes.

For the reconstruction, uniqueness identifies the given construction
with the one in `twistedSubtraction`. Obtain a compact bound for its
ordinary subtraction at the given test class. By `twistedStableHeight`
the height fibres outside a finite set avoid the conjugacy saturation of
this bound. Each regular evaluation is geometric and carried on its
fibre, so the assumed equality implies vanishing at every omitted
height. `OrbitalChart.compactClass` now gives the asserted sum of slices.

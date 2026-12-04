# Smooth interval integrals on open parameter domains

A smooth family `h (x,t)` on an open product can be restricted to the
fixed compact interval in its second variable. This gives a smooth map
of `x` into the space of continuous functions on that interval with
the supremum norm. The continuous linear integral on this function
space gives smoothness of the interval integral. Evaluating the
Fréchet derivative at each time recovers the first-variable derivative
of the original family by the chain rule. Applying the same integral
to the derivative gives the directional derivative formula.

For an open domain containing the parameter set times the compact
interval, the tube lemma supplies an open product neighbourhood at
each parameter. This extends both formulas to the open-domain version
without requiring a single larger interval to work at all parameters.
The argument follows the compact-family construction in
`CompactParameterSmoothness` and uses the integration map from
`SmoothIntervalParameterIntegral`.

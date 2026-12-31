# Evaluating the two possible character pullbacks

`descentRootPlaces` proves `DescentRootPlacesStatement`, implementing
the root comparison in Mœglin–Waldspurger, vol. 2, VII.1.7 (3), p. 765.
It assumes `DescentRootPlaces.Charts` for the given `OutsideChanges`.
At each finite place outside \(V\) these charts supply a quotient
\(\xi:T\to T'\) from the ambient torus to the endoscopic torus, opposite
to the direction of the change of stable parameters. The pullback
identity and the types of the roots are hypotheses on these charts.

The proof first checks two identities in the actual rational points of
the split tori. Evaluating a character after applying \(\xi\) is the
same as evaluating its pullback, by associativity. Evaluating a sum of
two copies of a character squares the unit. Indeed composition into the
multiplicative group carries the sum to pointwise multiplication, and
both identifications used to pass from rational points to units are
multiplicative.

Take any representative of the localized endoscopic parameter, with
torus coordinate \(t'\) and root \(\alpha'\). Surjectivity of the
geometric torus map gives \(s\) above \(t'\). The chart's lifting law
supplies the origin for a presentation of the image pair. The equation
`OutsideChanges.localize` puts this pair in the localization of the
correct global class.

The chart identifies the two coordinate norms with the ordinary
character value and the orbit character value. The character
\(N\alpha\) in `orbitRoot` sums the distinct roots of the orbit once
each. Apply the two identities to \(\xi^*\alpha'=N\alpha\) or
\(\xi^*\alpha'=2N\alpha\). This gives \(z=w\) or \(z=w^2\)
for the corresponding ambient root value \(w\), preserving the type
two or three hypothesis in the square case. The endoscopic root has
type one, so no second sign is required there. Quantifying over all
representatives gives `RootComparison`. The second conclusion follows
by applying the premise `ParameterPlacesStatement` to that comparison.
Thus `Good` for the ambient image implies `Good` for the endoscopic
parameter. This concerns the unit and reduction tests (nr1) and (nr2).
The level and inertia tests are separate.

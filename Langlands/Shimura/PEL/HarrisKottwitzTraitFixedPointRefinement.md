# Same-frame lifts for the Harris fixed-point coefficient calculation

The coefficient system uses normal refinements on the target level and
common refinements for the two Hecke legs. For a represented fixed tuple with
a chosen away frame, `PointCountHeckeCoefficients.fixedPointRefinementLift`
attaches the orbit of that frame at the common refinement and takes its
point on the trait model. The lift projects to the original fixed point.

The away-orbit equation in Kottwitz's virtual Frobenius construction provides
an element of the coarse target compact open. Its inverse is the tame
transporter on the first-leg lift. Evaluation at the identity of the away
algebra shows that this element is determined by the frame, since the frame
is injective and a similitude is determined by its underlying unit. The
same element therefore witnesses the refined tuple relation at every
coefficient stage. The Lean proof passes that relation to trait models,
uses the prescribed deck action on each cover, and composes with the
inverse of the spectrum map of arithmetic Frobenius. See Kottwitz,
*Points on Some Shimura Varieties over Finite Fields*, JAMS 5 (1992),
§16, pp. 429–430.

The first-leg transporter and the transition transporters are \(1\).
Consequently the first-leg lifts come from the same frame at the target
refinements and are compatible with the transition maps of the coefficient
covers.

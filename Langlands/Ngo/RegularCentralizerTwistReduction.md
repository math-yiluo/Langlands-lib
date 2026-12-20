# Applying the balanced product to the adjoint quotient

`regularCentralizerTwist_of_inputs` uses `RegularCentralizerComparisonStatement`
and `FppfTorsor.TwistedTorsorStatement` to obtain the object construction
of Ngô §2.2. The adjoint action has its required description on affine
points by `Lie.vectorActions`. The comparison gives a commutative section
stabilizer and the equivariance of the chosen extension. The Lie scheme
is separated, hence the universal stabilizer is affine over it and so is
the pullback to the Kostant section over the characteristic base.
These properties allow `sectionTorsorTwist_of_twist` to apply at every
parameter with the same extension.

`regularCentralizerTwist` obtains the full statement by applying `regularCentralizerTwist_of_inputs`
with `regularCentralizerComparison`, `FppfTorsor.twistedTorsorStatement`.

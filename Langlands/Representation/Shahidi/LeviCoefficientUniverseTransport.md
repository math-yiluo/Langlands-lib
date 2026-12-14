# Transport of Levi local coefficients across carrier universes

`pairTransport` takes the external tensor product of the forward maps of two representation equivalences. The two source spaces of the representations may belong to a different universe from the target spaces. This version of the construction in `LeviCoefficientInducingMap` allows a simultaneous universe lift of both blocks.

The tensor map respects source covariance and hence sends every smooth source section to a smooth source section. A nonzero Whittaker form on each original block transports by composition with the corresponding inverse equivalence. The new form is still nonzero, and on pure tensors the product pulls back to the original product form.

`isLeviShahidiLocalCoefficient_of_equiv` uses these facts to descend a coefficient from the target pair, assuming smoothness there and existence of a coefficient on the original pair. `IsLeviLocalCoefficient.pullback` uses the original coefficient for existence of the intertwining integral and the nonvanishing test. The transported equation supplies the claimed value with all three measures unchanged.

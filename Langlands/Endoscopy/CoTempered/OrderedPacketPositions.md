# Packet operators in opposite positions

`OrderedPacketPositionsStatement` specializes the parabolic comparison
of `OrderedPositions` to the packet operators used in the co-tempered
application of AGIKMS §6.5. It consists of two implications.

* Fix any packet presentation and a class in the residual support.
  On an induction of finite length, the unit law at the identity and
  the composition law on Weyl translates imply that **every** paired
  self-map is bijective. The extensions are the given equivalences.
  Composition with the inverse Weyl element detects the kernel, and
  the module of sections is Artinian.
* Assume `OrderedPositionsStatement`, `OrderedSectionsStatement` and
  `OrderedCoefficientsStatement`. Fix a rational opposite-induction
  comparison and a pair of presentations with the residual key
  identification and occurrence equivalence of
  `OrderedConnected.Comparisons`. In the one-block case for the
  co-tempered presentation, assume `OrderedLifts.Realization` for both
  presentations over the same `StarCommonField`. Then `Paired` implies
  `OrderedConnected.Comparisons` for those very operators and occurrences.

Here `coefficient` is the tensor product of the GL factors with the
residual representation in `GeneralLinear.inducing`. It is smooth by
admissibility and has finite length by irreducibility. `Paired` fixes
one pair of parabolic charts. For each original residual occurrence it
uses `residualEquiv` followed by the given occurrence equivalence to
select the co-tempered class. `AtClasses` requires the signed Levi
relation for these coefficients. In the one-block case it also requires
the deformation of the two normalized full-flip operators before
applying their extensions.

The two implications isolate the use of the Arthur unit and composition
laws in passing from those deformations to regularity of the actual
self-maps. They leave the parabolic geometry, the signed relation and
the deformations as hypotheses.

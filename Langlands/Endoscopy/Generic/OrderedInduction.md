# Genericity by induction with ordered orbital tests

`OrderedInductionStatement` is a conditional reduction of AGIKMS,
Theorem D.1.2 and Corollary D.1.3, pp. 180–181, using the calculation of
Appendix D.3. It concerns a family of classical packets indexed by a
set `M` of keys of one packet table over a characteristic-zero
nonarchimedean local field.

For a key `x` and datum `w'`, `OrderedSplits` quantifies over every
connected sign with nonzero class modulo the central relations. For
each such sign one must give a transfer and a choice of splitting with
both factor keys in `M`. The two keys must satisfy the specified child
predicate. The full packet labelled at `w'` must satisfy `ProductECR`
for this endoscopic datum. For every realization of the tensor packet
on the two sides one must have `TableOrderedInputs`, including the
charts, germ models, orbit hypotheses, distinguished normalization and
ordered tests for the original matching equation.

In particular the source `AtOrbit` hypothesis at `w'` in each split
**already requires** the individual bound `AtMostOne w'`. For each
member, any nonzero Whittaker functional must span its space of such
functionals. The analogous bound at every prescribed regular index
of either factor is also part of its `AtOrbit` hypothesis. These
conditions allow zero spaces and impose no count of generic members.

1. For a tempered key whose packet has more than one member, assume
   `OrderedSplits` with child predicate `LowerGeneric x`. This requests
   genericity in the sense of D.1.1 for every Whittaker datum on each
   factor once it is shown to be tempered and of strictly smaller
   standard dimension. The statement recovers the memberwise bound at
   `w'` from one such split and deduces that the packet has exactly
   one generic member with pairing identically one.
2. Fix table transfers. At each tempered singleton and each datum assume
   either that the group is trivial or that the principal identity
   `ECR1` and `PrincipalCalibration` hold there. At every larger
   tempered packet and every datum require `OrderedSplits` with the
   child predicate constantly true. Then every tempered key in `M`
   satisfies `UnitMultiplicity` and `GenericAt` at every datum. For
   nonsingletons the individual bound in `UnitMultiplicity` comes
   from the source orbit hypothesis just described.

The second assertion takes no lower genericity hypothesis. The local
tests and the character identities specified above remain inputs.
The induction parameter is the standard dimension of an individual
key. See `Descent` for the distinction from the size of a product packet.

# Proper transfer and the generic member of a classical packet

`OrderedGenericStatement` gives two conditional nonarchimedean results
for the classical packet table, derived from the argument of AGIKMS,
Theorem D.1.2 and Corollary D.1.3, pp. 180–181, and Appendix D.3,
pp. 183–185. Both conclusions are for the connected packet at the
specified Whittaker datum. There is exactly one generic index and its
component character is identically one. The conclusion also records the
memberwise Whittaker bound, which the proper step takes from the orbit
hypothesis below.

## The proper step

Fix a tempered key \(x\), a packet of size greater than one and a
Whittaker datum \(w\). The hypothesis `OrderedFactors` requires the
following choices for every nonidentity element of the connected
component group in the packet labeling.

* Choose a connected sign lifting the element with nonzero class in
  the full quotient. Choose a `PacketTable.Transfers` for the **whole
  table**, comprising principal data at every key, a transfer and
  ordered choices at every key and sign. At the selected key and sign
  both factor keys must lie in the family. Supply admissibility and
  irreducibility of the external products there. The whole choice may
  depend on the element.
* Supply `ProductRows` and `GridSpan` for the ordered cuts and
  `TableOrderedInputs` for this product. These include the comparison
  of matching with orbital rows, generation of the matching grid,
  the group charts, orbit separation and Whittaker lattices, symmetry,
  invariant fibers and normalized transfer tests on the Lie algebras.
  In every split the source `AtOrbit` at \(w\) already requires that,
  for each member, any nonzero Whittaker functional spans its space of
  Whittaker functionals. This is the entire first clause of
  `UnitMultiplicity`. The factor `AtOrbit` hypotheses impose the same
  bound at each specified regular index. These bounds allow all the
  spaces to vanish. Existence of a generic member, uniqueness of its
  index and triviality of its character are deduced in the proper step.
* Assume ECR2 for the full packet at \(w\) and this split. This is the
  identity for a matching **pure tensor**.
* Impose the indicated lower hypothesis on the two factor keys.

For this step the lower hypothesis is `PairGeneric`. For every pair of
Whittaker data the external tensor product packet has exactly one generic
member and its product pairing is one everywhere. Thus the lower input
concerns the packet on the endoscopic product. There is no principal
character identity in the proper step.

## Descent

For every tempered key in the family and every datum, assume the same
proper hypotheses for packets of size greater than one, with the lower
hypothesis omitted. At a singleton require either that the group is
trivial or that there is a choice of transfers for the whole table
with ECR1 and `PrincipalCalibration` at that key and datum. This gives
the conclusion at every tempered key. For packets of size greater than
one the memberwise bound again comes from the source `AtOrbit`.
The induction uses the standard dimension of each factor separately, as in `Generic.Descent`.

These results leave the construction of the orbital, Whittaker and
normalization data as hypotheses. They require no local intertwining
relation.

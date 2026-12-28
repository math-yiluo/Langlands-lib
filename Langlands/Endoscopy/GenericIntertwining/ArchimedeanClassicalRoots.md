# Restricted roots on the classical central lattice

`RootModel L S` combines the matrix identification of the regular
element (`AtLevel`), membership of central cocharacter differentials in
the split part (`SplitMatrices`) and occurrence of the root entries
(`ClassicalEntries`). It implies `ReadsRoots L` for the canonical
evaluation map. For a standard level its `regular` lemma identifies the
regular element with evaluation at the level, since `ClassicalWeight.level_mem`
puts that level in the integral split centre.

The constructors all take the identification `AtLevel L S`. For the
form models they use `AtLevel.of_form` and the corresponding entry
computations in `ArchimedeanFormEntries`.

* `linear` assumes the identity matrix inclusion on the general linear
  group and the star anti-involution. Every real diagonal lies in the
  Lie algebra by the exponential criterion and is fixed by star.
* `unitary` assumes the negative-reversal Galois action. An invariant
  cocharacter already has opposite entries on reflected coordinates.
* `odd` and `symplectic` use `BC.Transporter.exp_rev`, valid on the
  entire lattice.
* `orthogonal` and `special` treat full and special even orthogonal
  groups. On the split model `Even.BasedTransport.rev_exp` applies.
  On the nonsplit model they require the Galois action `swapLast`.
  `even_opposite` applies `EvenLift.nonsplitDual` with the central
  cocharacter itself as level. It is invariant, so the last coordinate
  vanishes and the two fixed axes have exponent zero.

This comparison concerns the Lie roots for the specified matrix models
with their module topologies and the positivity hypotheses of the
isometry models. It makes no assertion about the action of the other
component on an inducing representation.

# A common tangent normalization for regular centralizer measures

`nonempty_referenceCentralizerHaar` chooses a Haar measure on the
ordinary centralizer of the reference point. This group is
commutative by the split regular matrix commutant calculation,
so its Haar measure is right invariant as well. The basis of
`CentralizerTangentVolume.ofScale` and the eventual Cayley volume
formula of `KottwitzOrdinaryCayleyVolume` define the reference
tangent volume, with scale equal to the positive coefficient of
that formula.

`ReferenceCentralizerHaar.exists_associatedOrdinaryHaar` pushes
this measure forward by rational conjugation.
`ReferenceCentralizerHaar.exists_associatedTwistedHaar` pushes it
forward by scalar extension followed by conjugation at a split
exact norm. Both continuous point isomorphisms carry Haar measure
to Haar measure by the open mapping theorem for the centralizers,
and right invariance follows by transporting the right translations.

The transported tangent bases satisfy the geometric comparison with
the identity matrix, whose determinant is one. In the ordinary case
the preimage of a box is the reference box by conjugation
equivariance. In the twisted case the preimage formula of
`KottwitzSplitChartTangentHaar` gives the same conclusion at
sufficiently high levels. The target boxes are continuous images
of compact reference boxes and hence Borel. The pushforward formula
therefore gives both associations with the chosen reference
tangent volume.

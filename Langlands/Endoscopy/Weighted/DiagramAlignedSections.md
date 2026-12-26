# Signed words from aligned absolute sections

For the normalizer comparison in Mœglin–Waldspurger I.6.3(13),
`AbsoluteWord` records an absolute group, torus, root orientation and
word together with the two homomorphisms relating it to a prescribed
word on the common group. The normalizer homomorphism is equivariant
and carries each pulled word to the prescribed word. `Law` supplies the
section axioms for a specified label function.

`Normalizers.Alignment.geometricSections` and `dualSections` construct
the `SignedAction.Words` inputs for the signed argument calculation.
Both use the given alignment of a pair of normalizers at the torus
point, a based diagram twist, compatible actions and positive chambers,
and the agreement of the numerical row with multipliability. Each
construction takes the two absolute section laws together with additive
lattice evaluations and their compatibility with transport, the orbit
sums and the point coordinates.

* The geometric construction uses the coroot lattice, the centralizer
  root description in characteristic zero and `DiagramFolding`. The
  ambient and centralizer label computations give the two signs with
  the norm value on the geometric point.
* The dual construction uses the root lattice and an injective indexing
  satisfying `EndoscopicRoots`. The second normalizer uses the quotient
  pullback on that lattice. The dual coordinate can be the norm
  value or its inverse on each row. Inversion leaves the tests against
  $1$ and $-1$ unchanged, so either orientation gives the same sign.

For each pair, `Alignment.ofSections` turns the two label identities
into multiplication laws and gives the ratio coordinate and point
identity. In the second label identity the coordinate embedding is
conjugated by the inverse of the aligning element.

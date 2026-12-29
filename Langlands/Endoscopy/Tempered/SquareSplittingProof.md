# The change cocycle for a common rational square

`squareSplitting` proves `SquareSplittingStatement`. The proof uses the
torus part of the change of \(a\)-data calculation in
`TransferFactor.ADataChangeSplitting`. The special form of the ratio lets
us compute its cohomology class before applying local duality.

Start with a witness to `IsDeltaIValue`. Keep its conjugating element and
torus isomorphism. `KernelRows.transport_all` splits the base changed
maximal torus over the separable closure and constructs its root datum.
Invariance of the lattice pairing and Galois transport of the actual roots
and coroots give the Galois root pairing. `ADataChange.exists_transport`
then identifies the roots with the pinned roots on the cover, providing a
choice of positive roots and the lifted coroots. For this construction
alone we use the trivial dual element and the set of all roots. The
original \(s_T\) and its restriction in the value predicate stay fixed.

Write \(b\) for the image of \(r\) in \(K^\times\). Multiply the data on
both tori by \(b^2\). This preserves their pullback identity and the
Galois and sign rules, since every Galois automorphism fixes \(b\).
For each root the ratio of the new to the old data is
\[
   b^2=d(\alpha)d(-\alpha),\qquad d(\alpha)=b .
\]
The family \(d\) is Galois equivariant, so
`Family.class_eq_one_of_factor` makes the change class trivial.

As in `ADataChange.value`, multiply the original locally constant
cocycle by the change cocycle. `Transport.part_change` verifies the
splitting identity for the new data with the same Weyl representatives.
The new class equals the old one, so the original torus pairing still
witnesses \(v\). Applying this construction with \(r^{-1}\) proves the
reverse direction.

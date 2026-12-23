# Descent of the relative transporter

Use a Galois pinning over \(K/F\) with ordinary action preserving the base.
Let \(A,E\) be Kostant charts for the same geometric group and Lie algebra,
at regular Cartan points \(z,y\). The group coordinate maps are the inverse
of the affine base change equivalence. For each coefficient automorphism
\(\sigma\), `CommonAction` requires a common Weyl translation \(w\) giving
the two transported toral vectors, with the translated Cartan coordinates,
and the identity
\[
 \sigma(t_i)=t_{w(\sigma i)} .
\]
Here \(\sigma i\) is the ordinary action on the root index.

Assume the Weyl order and simple coefficients are units, and \(t\) is an
even square root of the ratio of root values. For fixed targets \(X,Y\)
in the respective cells, `common_transport` gives geometric points \(g,m\)
with \(m\) fixed by every coefficient automorphism. In the two charts \(g\)
carries the first toral vector to \(X\), and \(mg\) carries the second to
\(Y\).

The proof compares rational and affine evaluation of a coroot using the
unit coordinate on the multiplicative group. Galois transport of coroot
values then follows from `cocharacterLattice.rationalValue_galoisRepresentation`
and `GaloisPinningData.galoisAction_coroot`. Since the ordinary action permutes
positive roots, the product \(Q(t)\) transforms into \(Q(t\circ w)\).
Take normalized lifts \(C,D\). The charts preserve both unipotent subgroups,
so the transformed lifts are normalized at the transformed sources.
`PinnedTransition.ratio_invariant` now makes \(D Q(t) C^{-1}\) Galois fixed.
Use this element for \(m\) and \(C\) for \(g\) in geometric coordinates.
The second transport identity follows because \(Q(t)\) fixes the toral vector.

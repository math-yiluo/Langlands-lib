# The pointwise segment quotient and holomorphy

`SegmentQuotientHolomorphyReductionStatement` deduces the real and
complex conclusions of `SegmentQuotientHolomorphyStatement` from the
restricted normalized cocycle, inversion-product denominators,
admissibility of block induction and segment realization. The proof
`segmentQuotientHolomorphy_of_inputs` specializes
`segmentQuotientHolomorphyFor_of_inputs` to the real and complex
parameter systems, using entireness of their pair epsilon factors.

The reduction uses the diagram in Mœglin–Waldspurger, §I.11 (ii),
pp. 641–643, and the argument with a right inverse in §I.8, p. 634.
The Lean proof implements that step in the compact picture with
global presentations and cleared denominators. [Article](https://www.numdam.org/articles/10.24033/asens.1595/)

Write \(A_6=N(\sigma,ww'\pi',ww'\lambda'(\cdot))\). The source
parameter of \(A_6\) is the within-segment reversal of \(\lambda\).
Because \(\sigma\) preserves the order within each segment, its inversion
differences involve distinct segment centers. The supplied inversion
denominator for \(A_6\) restricts to a nonzero entire function and
splits into affine hyperplane factors through \(s\) and an entire factor
nonzero at \(s\).

For any inclusion \(E\) in the target statement, choose a regular
presentation of \(A_2\) at each parameter in the regular locus of the
chosen \(A_1\) presentation. There the cocycle \(A_3=A_2\circ A_1\)
puts the numerator of \(A_3\) in the range of \(E\). Weak entireness
extends the containment to every parameter. The image inclusion
hypothesis at \(s\) gives the reverse containment there. Admissibility
of the induction included by \(E\) follows from its injection into
the ambient admissible induction at segment parameter zero. Using the
cleared cocycle \(A_5=A_6\circ A_3\),
`exists_regularQuotient_of_hyperplaneProduct` cancels the hyperplane
factors and gives a numerator for \(A_6\circ E\) with denominator
nonzero at \(s\).

For \(A_4\), segment realization supplies an inclusion \(E\). The
numerator of a regular presentation of \(A_2\) at \(s\) has image in
\(E\) on the regular locus of that presentation and hence everywhere.
`MeromorphicFamily.exists_compThroughImage` composes it with the
regular quotient presentation through \(E\). The denominator of this
composite is the product of the two regular denominators.

To identify that composite with the restriction of the normalized
product, the proof first composes full presentations of \(A_2\) and
\(A_6\). Their pullback regular loci have a common point, so the
full composition can itself be restricted. The normalized cocycle
in §I.1 (1), p. 607, identifies the full composition after clearing
denominators. The quotient identity and the restricted cocycle
then compare the two restricted numerators wherever the denominator
of \(A_6\) is nonzero. The identity theorem extends the cleared
comparison to every parameter, so the composite through \(E\) is a
regular presentation of \(A_4\) at \(s\).

# Minimality of cuspidal parabolic pairs

`complexCuspidalMinimal` proves `ComplexCuspidalMinimalStatement` by applying
`ParabolicPair.isMinimal_of_complex_isCuspidal`. This is a consequence of the
Cartan description of cuspidality in `CayleyRankOneCartan` and the decomposition
of a θ-stable Cartan in `CartanTraceForm`.

Choose a θ-stable Cartan subalgebra whose split part is the given split part.
Since the Cartan is self-normalizing, any Lie algebra element commuting with it
belongs to it. For a compact direction \(K\) of the Cartan, \(iK\) belongs to
the Lie algebra by hypothesis and still commutes with the abelian Cartan. Thus
\(iK\) lies in the Cartan. The dagger identity makes it self-adjoint, placing
it in the split part.

A self-adjoint Lie algebra element centralizing the split part therefore
commutes with every \(iK\), and cancellation gives commutation with \(K\).
Decomposing each Cartan element as a sum of compact and split directions now
shows that the element centralizes the Cartan. Self-normalization puts it in
the Cartan, where self-adjointness puts it in the required split part.

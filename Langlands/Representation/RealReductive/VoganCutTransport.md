# Recognizing the pair of a Cartan grading

`VoganCartan.CartanSource` concerns a geometric map $i$ from a pair with
group $K_D$ to the ambient pair of $R$. The Lie map is injective. A
`CompactMatch` identifies $K_D$ with the compact Cartan and respects the
group map of $i$. The source compact algebra maps into the complex Cartan,
source velocities belong to the source compact algebra, and every curve
tangent in $D$ admits some velocity in the source pair.

These conditions let us recognize the pair associated with a cut from
`VoganCutPair`. For `lift_velocity`, lift a curve of Cartan velocity by
`CompactMatch.lift` and then by the source condition. Uniqueness of the
ambient derivative identifies its image velocity. In `compact_iff`, apply
this argument to each compact Cartan one-parameter group. Its velocity
belongs to the image of the compact algebra. By `compact_le_of_real` this
image contains the intersection of the complex Cartan and the ambient
compact algebra. The other inclusion follows from the assumptions and
preservation of compact algebras. Injectivity gives the membership criterion.

If the image Lie algebra equals the sum of nonnegative weight spaces of a
cut, `lieEquiv` restricts the given Lie map to this sum. Its inverse and the
inverse compact group identification define the reverse pair map. The
compact membership criterion and `lift_velocity` supply the reverse compact
and tangent conditions. This yields `transport`, a `PairTransport` over the
ambient pair. Given an equivalence of coefficients along these maps,
`derived_iff` applies `PairTransport.derived` in both directions, preserving
the degree and the output.

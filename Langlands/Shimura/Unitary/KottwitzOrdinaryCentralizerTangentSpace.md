# Ordinary centralizer tangent space

For a point \(x\) of the similitude group over a coefficient field \(S\),
`ordinaryCentralizerTangentSpace` is the subspace of
\((S\otimes_{\mathbb Q}A)\times S\) defined by `IsCentralizerTangent` with the
identity twist. In these coordinates the equations are

\[
X+\sigma(X)=b\,1,\qquad xX=Xx.
\]

The involution is \(S\)-linear, the scalar inclusion is \(S\)-linear, and
left and right multiplication by the fixed unit part of \(x\) are
\(S\)-linear. The Lean construction uses these operations to show closure under
zero, addition and scalar multiplication.

`CentralizerTangentVolume.ofScale` constructs a reference tangent volume
for \(x\) over the base field of the chart, with a prescribed positive scale.
Finite dimensionality of \(A\) over \(\mathbb Q\) passes to the tensor product,
then to the product with the multiplier coordinate and to this subspace.
The finite basis of the subspace gives the tangent basis in the ambient
coordinates. The basis representation and injectivity of the subspace
inclusion give existence and uniqueness of the coordinate expansion required
by `IsCentralizerTangentBasis`. The construction uses the tangent equations in
`KottwitzOrbitalCentralizer` and their ordinary form
`isCentralizerTangent_id_iff` in `KottwitzCayleyChart`.

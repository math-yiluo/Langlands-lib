# Compact intertwiners for the cochains of a Harris summand

Let \(S\) be a compact- and Lie-stable subspace of the compact-finite part of
a Harris real representation, and let \(W_{\mathbb C}\) be the complex scalar
extension of the finite-dimensional algebraic coefficient. In degree \(q\),
`harrisPacketSummandUnitaryCochainsEquiv` identifies the relative cochains on
the unitary pair with
\[
\operatorname{Hom}_{K^1}
\bigl(\bigwedge\nolimits^q(\mathfrak g^1/\mathfrak k^1)
\otimes W_{\mathbb C}^{\vee},\, S\bigr).
\]
Here \(K^1\) and its complexified Lie algebra \(\mathfrak k^1\) are the compact
group and compact Lie algebra of the matrix unitary stabilizer pair. The
actions on \(S\) and \(W_{\mathbb C}\) are pulled back from the actual
archimedean pair via `harrisPacketUnitaryPairInclusion`.

The matrix chart pulls a compact tangent curve back to a real Lie direction.
The multiplier stays at one on the curve and has derivative zero. The
involution sends the curve to its inverse and negates its tangent direction,
so the coordinate-jet criterion differentiates the coefficient action. The
restricted \((\mathfrak g,K)\)-module property gives the weak derivative on
\(S\). The weak tensor derivative then supplies the compatibility needed by
`tensorCochainsEquivTangentIntertwiners`, which moves the finite-dimensional
coefficient to the source by tensor–dual adjunction.

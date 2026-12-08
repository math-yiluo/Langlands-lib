# Exactness of archimedean block induction in one coordinate

`blockInductionSubquotient` proves both clauses of
[`BlockInductionSubquotientStatement`](BlockInductionSubquotient.md) over
the real and complex fields. Write \(I_j(W)\) for `inducedCoordinate A s j W`,
the subspace defined by the product span condition on the compact Levi slices.
The construction uses the compact picture in Wallach, *Real Reductive Groups I*
(1988), Lemma 5.2.2, pp. 140–141, where compact restrictions for admissible,
finitely generated inducing data have finite-dimensional coefficient range.
The normalized two-block product is defined in Badulescu and Renard,
*Unitary dual of GL(n) at archimedean places and global Jacquet–Langlands
correspondence* (2010), §2.4, Definition 2.2, printed p. 1123.

## Stability and the kernel

Compact right translation shifts the slice argument. For a stable coefficient
space \(W\), closure under right differentiation follows from
`CompactSections.rightDerivative` with \(W\) in coordinate \(j\). Complex
linearity gives stability under the complexified Lie algebra.

For a surjective coefficient intertwiner \(a\), compact semisimplicity gives a
compact-equivariant section \(m\). Extend these coefficient operations
linearly to scalar functions and apply each one in coordinate \(j\) of the
Levi slice. The forward operation intertwines both coefficient actions, so
the `TransferData` formula gives an induced \((\mathfrak g,K)\) intertwiner
\(\Phi\). The operation for \(m\) extends by `compactTransfer`. On compact
slices the composition in the forward direction applies \(am=1\), which
gives a right inverse to \(\Phi\) by determination from compact slices.

If \(\Phi f=0\), applying \(1-ma\) in coordinate \(j\) recovers each compact
slice of \(f\) and places it in the product span with coefficient
\(\ker a\). Conversely, \(a\) kills the selected coefficient on each product
generator of that span, so \(\Phi\) kills \(I_j(\ker a)\). Every linear
extension of \(a\) to scalar functions gives the same operation on the
source product span.

## The quotient

Let \(p:W\to W/U\) be the quotient map, and let \(a\) be the given surjection
from the replacement block to \(W/U\). Compact semisimplicity supplies
sections of \(p\) and \(a\). These give compact-equivariant coefficient
maps \(\ell\) and \(m\) with \(p\ell=a\) and \(am=p\). The forward compact
transfer from \(\ell\) takes values in \(I_j(W)\). Compose it with the
quotient projection onto \(I_j(W)/I_j(U)\). This construction uses the
restricted quotient of the induced module.

The forward transfer is compact-equivariant. Its Lie commutator in
coordinate \(j\) takes values in \(U\) because \(p\ell=a\) intertwines the
Lie action. The other coordinates contribute zero. The compact transfer
derivative formula therefore places the induced commutator in \(I_j(U)\),
which makes the composite a Lie intertwiner. To prove surjectivity, lift an
induced representative with the compact transfer from \(m\). The difference
between that representative and the forward transfer of the lift has
coefficient \(1-\ell m\) in coordinate \(j\), with image in \(U\). If \(a\)
is injective, \(m\ell=1\) and \(m\) kills \(U\). A vector in the kernel of the
composite has every compact slice zero by applying the operator for \(m\)
to the forward slices.

For any scalar lift specified in the quotient clause, the difference from
\(\ell\) lands in \(U\) on the coefficient module. Changing the induced
representative also changes its slices by the product span with coefficient
\(U\). Adding the two differences proves the stated formula for arbitrary
lifts and representatives.

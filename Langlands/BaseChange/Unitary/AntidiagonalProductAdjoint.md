# The antidiagonal adjoint on products of matrix algebras

Let \(E_w\) be commutative \(R\)-algebras, with partner factors indexed by \(\bar w\). Let \(c_w\colon E_{\bar w}\to E_w\) be \(R\)-algebra maps whose double application on the coefficient product is the identity. Then `Langlands.BaseChange.Unitary.antidiagonalProductAdjoint` sends entry \((w,i,j)\) to the conjugate of entry \((\bar w,\operatorname{rev}(j),\operatorname{rev}(i))\). The antidiagonal transpose reverses multiplication and the coefficient maps preserve it.

The restriction `antidiagonalPatternAdjoint` applies whenever the supported entries are stable under partner reversal. Over a finite index set, tensoring the coefficient product defines new partner maps and preserves the double-conjugation identity, as verified on pure tensors and sums. The entrywise scalar-extension equivalence then intertwines the two adjoints by the same tensor calculation on the supported matrices.

# A Hilbert representation tensored with a matrix type

Let \(E\) be a complex inner product space and let \(H\) be the Hilbert sum
\(E^{\oplus m}\), realized as `PiLp 2 (fun _ : Fin m => E)`. For a complex
\(m\times m\) matrix \(A\) and a bounded operator \(T\) on \(E\),
`matrixTensorOperator A T` is the operator \(A\otimes T\) on \(H\):

\[
  (A\otimes T)(x)_i=\sum_{\ell} A_{i\ell}\,T(x_\ell).
\]

It is multiplicative (`matrixTensorOperator_mul`), sends \((1,1)\) to the
identity, is additive in \(A\), and sends a scalar matrix with the identity
operator to scalar multiplication. A matrix unit \(E_{ab}\) tensored with the
identity moves the \(b\)-th coordinate to the \(a\)-th place
(`matrixTensorOperator_single`). If \(A\) is unitary and \(T\) preserves inner
products, then \(A\otimes T\) preserves the Hilbert-sum inner product
(`inner_matrixTensorOperator`); the proof expands both inner products and uses
\(\sum_i \overline{A_{i\ell}}A_{ij}=\delta_{\ell j}\).

For groups \(A\) and \(K\), a representation \(\pi\) of \(A\) on \(E\) by
bounded operators and a matrix representation \(\tau\colon K\to M_m(\mathbb C)\),
`matrixTensorRepresentation π τ` is the representation
\((a,k)\mapsto \tau(k)\otimes\pi(a)\) of \(A\times K\) on \(H\). This is the
action on a finite Hilbert sum used by `isotypicHilbertEvaluation` in the
module `IsotypicHilbertEvaluation`.

## Main statement

`MatrixTensorRepresentationStatement π τ` assumes that \(\pi\) is jointly
continuous, unitary and topologically irreducible, that \(\tau\) is continuous
and unitary and has no invariant subspaces of \(\mathbb C^m\) other than \(0\)
and \(\mathbb C^m\), and that \(m>0\). It concludes that the tensor
representation is jointly continuous, unitary and topologically irreducible.
`matrixTensorRepresentation_statement` proves it.

Continuity holds because each coordinate of \(\tau(k)\otimes\pi(a)x\) is a
finite sum of products of a continuous matrix entry with the continuous map
\((a,x)\mapsto\pi(a)x_\ell\).

For irreducibility, the published theorem
`Langlands.Plancherel.FiniteMatrixOpenness.matrix_irreducible_iff_adjoin_eq_top`
(Burnside's theorem) shows that the matrices \(\tau(k)\) generate the full
matrix algebra. A closed invariant subspace \(W\subseteq H\) is therefore stable
under every \(B\otimes 1\), by induction on the generated algebra. Put
\(T=\{v\in E : v\text{ in coordinate }0\text{ lies in }W\}\). It is closed and
\(\pi\)-invariant, so it is \(0\) or \(E\). If \(T=0\), then applying
\(E_{0b}\otimes1\) to \(x\in W\) shows that every coordinate of \(x\)
vanishes. If \(T=E\), every \(x\) is the sum of the vectors
\((E_{b0}\otimes1)\) applied to \(x_b\) placed in coordinate \(0\), so
\(x\in W\).

## Finite vectors and admissibility

`isFiniteVector_matrixTensor_iff` treats a group \(K_c\) acting on \(H\) through
a group homomorphism \(\psi\colon K_c\to A\times K\), that is, by a
representation \(\rho\) with \(\rho(k)=(\pi\otimes\tau)(\psi(k))\). Let
\(\iota\colon A_0\to A\) be a group homomorphism and \(\sigma\) a representation
of \(A_0\) on \(E\) with \(\sigma(a)=\pi(\iota(a))\). Assume that the first
component of every \(\psi(k)\) lies in the image of \(\iota\), and that
\(\phi\colon A_0\to K_c\) is a group homomorphism with
\(\psi(\phi(a))=(\iota(a),1)\) for all \(a\in A_0\). Then a vector of \(H\) is
\(K_c\)-finite if and only if each of its coordinates is \(\sigma\)-finite. The coordinate projections
send the \(K_c\)-orbit span onto a space containing the \(A_0\)-orbit span of
a coordinate. Conversely, if \(F\) is the sum of the \(A_0\)-orbit spans of the
coordinates, the tuples with all coordinates in \(F\) form a finite-dimensional
\(K_c\)-invariant subspace containing the vector.

`isAdmissibleGKModule_of_coordinates` is a general criterion for
`IsAdmissibleGKModule`. Let \(\rho\) be a representation of \(K\) and let
\(\varphi\colon K_1\to K\) be a continuous homomorphism. Suppose there are
finitely many linear maps \(p_i\) to the space of an admissible representation
\(\sigma\) of \(K_1\) that intertwine \(\rho\circ\varphi\) with \(\sigma\) and
are jointly injective. Then \(\rho\) is admissible. For a continuous matrix
representation \(\tau'\) of \(K\), composing a \(K\)-intertwiner from
\(\tau'\) to \(\rho\) with the \(p_i\) gives \(K_1\)-intertwiners from
\(\tau'\circ\varphi\) to \(\sigma\). This defines an injective linear map into
a finite product of finite-dimensional spaces.

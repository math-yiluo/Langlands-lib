# The determinant on returning weights

Fix classical Levis \(L,M,N\) of the same kind and rank and two signed
permutations \(a,b\). Write \(P\) for the path on dual weights and \(R\)
for the path on reduced roots. The returning sets consist of the labels
crossed on the first step and crossed back on the second.

For a topological space \(G\) with a group structure, \(w\in G\), a
continuous character \(\eta:G\to\mathbb C^\times\), classical data
`J : Parameter w η L P` and any unit-valued function \(\lambda\) on the
lattice, `J.returnValue R λ` is
\[
 \left(\prod_{z\in R_{\rm ret}}\lambda(z)^{-1}\lambda(-z)^{-1}\right)
 \prod_{\beta\in P_{\rm ret}}\det(V_\beta(w)).
\]
This separates the two index sets in the scalar left by the reflection
formula. It needs no presentation of a Weil representation by blocks.

`Parameter.returnValue_eq` assumes that \(L\) is standard and satisfies
`ClassicalFold.Form` (trivial action, last-coordinate sign change in
even type, or negative reversal in linear type),
that `ClassicalWeight.Realizes` holds for \(P,x,c\) and
`ClassicalFold.Realizes` holds for an absolute path \(A\) and \(R\), all
for the same \(L,M,N,a,b\). Assume \(\eta^2=1\). For each returning
\(z\), given that \(z,-z\) have the same shape, require
\(\lambda(z)\lambda(-z)\) to equal the determinant at \(w\) of the
pinned class of that shape for \(\eta\). Then the return value is
`(J.torus x.val).toMul`, the evaluation at the split central
cocharacter \(x\).

The proof applies `leviDeterminant` on each weight. Summing the
cocharacters \(c(\beta)\) by fibres of restriction gives \(x\).
For the remaining determinants, `classicalPinned` decomposes the
pinned classes into pieces indexed by pairs \((\beta,z)\) and gives
the equality of the opposite shapes. Interchanging the two finite
sums in the exact Grothendieck group and applying the determinant at
\(w\) gives exactly the product cancelled by the inverse lambda factors.

* `complex_returnValue_eq` takes \(w=-1\) in the complex Weil group,
  \(\eta=1\) and \(\lambda=1\), with trivial Galois action on the
  lattice. Every pinned character then evaluates to one.
* `real_returnValue_eq` takes \(w=j\) in the real Weil group and the
  component character for \(\eta\). It uses `realLambda L t r hr`,
  the factor of `RealRoot.rank` for the shape, for any
  \(t\in\mathbb R^\times\) and \(r\in\mathbb R_{\ge0}\) with \(r>0\).
  The pinned determinants for split, paired and unitary shapes are
  \(1,-1,1\), respectively. The equality of opposite shapes reduces the
  lambda product to a square, evaluated with `complexRealLambda_sq`.

Both specializations retain standardness and both realization hypotheses.
The real specialization retains the form hypothesis.

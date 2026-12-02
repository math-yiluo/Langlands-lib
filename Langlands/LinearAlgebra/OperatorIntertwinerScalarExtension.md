# Scalar extension of intertwiners of families of operators

For vector spaces \(X,Y\) over a field \(k\) and families of endomorphisms
\((A_i)_i,(B_i)_i\) of \(X,Y\) indexed by the same type,
`Langlands.operatorIntertwiners A B` is the subspace of
\(\operatorname{Hom}_k(X,Y)\) cut out by \(fA_i=B_if\) for every \(i\).
For a field extension \(L/k\), `Langlands.operatorIntertwinersBaseChangeMap`
sends \(a\otimes f\) to \(a\) times the scalar extension of \(f\).
The scalar-extended map intertwines the extended operators by the tensor
product formula for `LinearMap.baseChange`.

`Langlands.operatorIntertwinersBaseChangeEquiv` shows this map is an
isomorphism when \(X\) is finite-dimensional, with arbitrary \(Y\) and
arbitrary index type. The proof uses
`TensorProduct.equivFinsuppOfBasisLeft` to take coefficients in a basis of
\(L\) over \(k\). For any extended intertwiner \(h\), the coefficients of
\(h(1\otimes x)\), viewed as maps of \(x\), are \(k\)-linear and satisfy
each original intertwining equation. This follows because applying an
extended operator acts on each coefficient by the original operator.
The images of the finitely many basis vectors of \(X\) give a finite union
of supports containing the supports for all \(x\). The sum of the
corresponding basis tensors with their coefficient intertwiners gives a
preimage of \(h\). Injectivity follows because the coefficients of the
image on \(1\otimes x\) recover the coefficients of the original tensor
as linear maps, by evaluating at every \(x\).

# A lower bound for the zero multiplicity of a commutator

Let \(F\) be an algebraically closed field, \(V\) a
finite-dimensional \(F\)-vector space, and \(T\) an
endomorphism of \(V\). The field and vector space universes
are independent. Let \(s\) be the finite set of eigenvalues of
\(T\), and write \(V_a\) for its maximal generalized
\(a\)-eigenspace. `EndomorphismAdjointMultiplicityStatement`
bounds the multiplicity of zero in the characteristic
polynomial of \([T,-]\) on \(\operatorname{End}_F(V)\) below by
\[
\sum_{a\in s}(\dim_F V_a)^2.
\]

The generalized eigenspaces give a direct sum decomposition of
\(V\). The proof embeds the product of their endomorphism
algebras into \(\operatorname{End}_F(V)\) by the block diagonal
map. On each block, \(T|_{V_a}-a\,1\) is nilpotent. Its
commutator action is also nilpotent, and the scalar term has
zero commutator. There are finitely many blocks, so the product
of these commutator actions is nilpotent. The block diagonal
map intertwines this product with \([T,-]\) and thus lands in
the maximal generalized zero eigenspace. The dimension of that
space equals the zero multiplicity, and the injective block
map gives the asserted lower bound.

The estimate concerns the adjoint characteristic polynomial
used to define regular elements in Harish-Chandra's
*Admissible invariant distributions on reductive \(p\)-adic
groups*, Introduction, printed p. 2. Its algebraic proof uses
the generalized eigenspace decomposition of a split
endomorphism algebra.

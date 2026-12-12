# Products of patterned matrix algebras

Let \(E_w\) be a family of \(R\)-algebras, and let \(p_w\) be a reflexive and transitive relation on the matrix indices for each \(w\). The algebra `Langlands.MatrixPattern.piSubalgebra` consists of families of matrices whose \((i,j)\)-entry in factor \(w\) vanishes outside \(p_w\). The equivalence `piEquiv` restricts each component to its supported matrix algebra.

The linear map `piEntryProjection` deletes the excluded entries in each factor and retracts the inclusion. Given coefficient bases, `piBasis` uses the factor, permitted entry, and coefficient index as its basis index. Over a finite index set, `piBaseChangeEquiv` distributes the tensor product over the product of matrix algebras and then applies the entrywise tensor equivalence on each supported algebra.

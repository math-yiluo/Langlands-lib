# Lattices stable under the standard matrix order

Let \(O\) be a principal valuation ring with fraction field \(F\). A full \(O\)-lattice \(\Lambda\) in \(M_n(F)\) stable under left multiplication by \(M_n(O)\) is of the form \(M_n(O)P\) for an invertible matrix \(P\). The definition `rightGenerator` chooses such a matrix with the membership criterion for \(\Lambda\).

Left multiplication by a matrix unit takes a specified row and places it in any specified row position, with the other rows zero. Thus a matrix lies in \(\Lambda\) exactly when its rows all lie in the same projected lattice. Projection preserves finite generation and fullness. An integral basis of the projected lattice extends to a basis over \(F\), and the matrix having those vectors as its rows is \(P\). Multiplication by \(P^{-1}\) takes each row to its coordinates in that basis. Those coordinates belong to \(O\) exactly for the vectors in the projected lattice.

# Numerical types of regular curve models

`NumericalType` records a finite set of component indices `Fin n`, the
positive integer multiplicities \(m_i\), the symmetric integer intersection
matrix \(A=(a_{ij})\), the positive integer constant-field degrees \(w_i\),
and the nonnegative integer component genera \(g_i\). The intersection
graph joins distinct indices when \(a_{ij}>0\). Its connectedness supplies
both `n ≥ 1` and the condition that each nonempty proper subset of indices
has an edge to its complement. The off-diagonal entries are nonnegative,
the matrix annihilates the multiplicity vector, and \(w_i\) divides \(a_{ij}\).

`NumericalType.HasGenus g` is the genus formula with the denominator
cleared, \(2(g-1)=\sum_i m_i(2w_i(g_i-1)-a_{ii})\).
`NumericalType.IsMinimal` excludes an index with \(g_i=0\) and
\(a_{ii}=-w_i\). `NumericalType.edges` counts each edge once using the
order on `Fin n`. `NumericalType.topologicalGenus` is \(1+e-n\) in
natural numbers, with \(e\) the number of edges. For a finite connected
graph this expression is nonnegative, so natural subtraction gives the
same value as integer subtraction.

`NumericalType.degreeMatrix` has entries \(a_{ij}/w_i\). The divisibility
of each row by \(w_i\) makes the division exact. `NumericalType.Pic` is
the quotient of \(\mathbb Z^n\) by the image of this matrix acting on
column vectors. The column of index \(i\) gives the coefficients
\(a_{ji}/w_j=a_{ij}/w_j\) of the image of the basis vector \(e_i\).

The source is the Stacks Project, *Semistable Reduction*, version
`ed88ff78`, literature ID `stacks-project-ed88ff78-semistable-reduction`,
SHA-256 `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
The locators are Definitions 3.1 and 3.4 (tags 0C6Z and 0C72, p. 6),
Definitions 3.11 and 3.12 (tags 0C79 and 0C7A, p. 8), and Definition 4.1
(tag 0C7H, p. 11). The arithmetic surface interpretation of these
invariants is Lemma 11.3 and Definition 11.4 (tags 0CA4 and 0CA5, p. 42).

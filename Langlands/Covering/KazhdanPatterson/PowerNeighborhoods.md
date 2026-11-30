# Powers preserve the identity neighborhood filter of a linear group

`PowerMapOpenAtOne G e` states that \(g\mapsto g^e\) maps the identity
neighborhood filter of a topological monoid to itself. In particular,
every sufficiently small element has an \(e\)-th root in any prescribed
identity neighborhood.

In a normed algebra the strict derivative at one of \(x\mapsto x^e\)
is multiplication by \(e\). This is the specialization at the
identity of Mathlib's `hasStrictFDerivAt_pow'`, whose sum of \(e\) terms
\(x^{e-1-i}\,h\,x^{i}\) collapses to \(e\,h\) at \(x=1\). If \(e\) is nonzero in the base field the derivative is
surjective, and the inverse function theorem gives the neighborhood
identity in the algebra. The open embedding of the units transfers it
to the unit group. Finite matrices with the row-sum operator norm give
`powerMapOpenAtOne_generalLinear` over any complete nontrivially normed
field.

This property supplies the local power roots used in comparing germs of
splittings in Kazhdan and Patterson, *Metaplectic forms*, §0.1,
printed pp. 42–43 (PDF pp. 9–10). The implemented proof uses the strict
inverse function theorem and also applies when the residue characteristic
divides \(e\) and \(e\) is nonzero in the field.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

# Unitriangular subgroups with entries in a ring and an ideal

Let \(F\) be a field, \(O\subseteq F\) a subring and \(\mathfrak a\subseteq F\) an additive
subgroup contained in \(O\) and stable under multiplication by \(O\) (an ideal of \(O\)). These
are the two hypotheses `h𝔞O` and `hO𝔞` of the module.

**Lower part.** `IsLowerUnitriangularIn 𝔞 g` says that \(g\in\mathrm{SL}_n(F)\) is lower
unitriangular with entries in \(\mathfrak a\) below the diagonal.
`IsLowerUnitriangularIn.mul` follows from the matrix product formula, since every product of
two entries below the diagonal or of an entry below the diagonal with a diagonal entry lies in
\(\mathfrak a\). `IsLowerUnitriangularIn.inv` applies `lowerUnitriangular_mem_of_roots`
(module `UnitriangularRootGeneration`) to the submonoid of matrices whose inverses satisfy the
predicate, which contains the lower root elements with parameters in \(\mathfrak a\).
`lowerUnitriangularIn` is the resulting subgroup, contained in `slLowerUnipotent`
(`lowerUnitriangularIn_le`) and containing the lower root elements with parameters in
\(\mathfrak a\) (`transvection_mem_lowerUnitriangularIn`).

Two conjugations preserve it:

- `diagonal_conj_mem_lowerUnitriangularIn`: conjugation by a diagonal matrix of determinant one
  whose entries are units of \(O\); the entry \((i,j)\) is multiplied by \(d_id_j^{-1}\in O\).
- `transvection_conj_mem_lowerUnitriangularIn`: conjugation by the simple upper root element
  \(1+tE_{k,k+1}\) with \(t\in O\), provided the entry of the matrix at the opposite position
  \((k+1,k)\) vanishes. The conjugate differs from the matrix only in row \(k\) and column
  \(k+1\), by \(t\) times entries of row \(k+1\) and column \(k\); the new diagonal entries stay
  equal to one and the entry \((k,k+1)\) stays zero because the entry \((k+1,k)\) vanishes.

**Upper part.** `upperUnitriangularIn O` is the intersection of the upper-unipotent subgroup with
the integral special linear group `integralSpecialLinear` (entries of the matrix and of its
inverse in \(O\)). `transvection_mem_upperUnitriangularIn` places the upper root elements with
parameters in \(O\) in it. `mem_upperUnitriangularIn_of_entries` shows that an upper
unitriangular matrix with integral entries above the diagonal belongs to it, by
`upperUnitriangular_mem_of_roots`; so the inverse entries are integral as well.
`diagonal_conj_mem_upperUnitriangularIn` is the diagonal conjugation as in the lower case.

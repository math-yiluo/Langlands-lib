# Unit-group indices and the dimension comparison of BK93 (5.1.2)

This module passes from the lattice identity of `SimpleDimensionComparison` to the group
statement of Bushnell–Kutzko (1993), Proposition (5.1.2), printed pp. 158–159.

`groupIndexRatio K₁ K₂` is the generalized group index
\((K_1 : K_2) = [K_1 : K_1 \cap K_2] / [K_2 : K_1 \cap K_2]\) of printed p. 158, as a rational
number.

## Unit groups and lattices

`subOneSubgroup` constructs the subgroup \(\{g : g - 1 \in D\}\) from an additive
subgroup \(D\) with \(1+D \subseteq J\) that is stable under left multiplication by \(J\).
If \(J\) is cut out by \(g-1 \in P\) and every element of \(1+P\) is a unit,
`relIndex_subOneSubgroup` identifies the index of this subgroup in \(J\) with the
additive index \([P : D]\).
`relIndex_eq_of_sub_one_mem_of_finite_relIndex` deduces \([J : K] = [P : Q]\) for unit groups cut out by \(P \supseteq Q\),
using an additive subgroup \(D\) of finite index in \(Q\) that is stable under left
multiplication by \(J\).

Applied to simple strata, using the carrier formulas \(H^1 = \mathfrak H \cap U^1(\mathfrak A)\) and
\(J^1 = \mathfrak J \cap U^1(\mathfrak A)\) of the stratum group properties
(`SimpleStratumGroupPropertiesStatement`), this gives:

- `relIndex_simpleJGroup_eq`: \([J^1_1 : J^1_1 \cap J^1_2] = [\mathfrak J^1_1 : \mathfrak J^1_1 \cap
  \mathfrak J^1_2]\);
- `relIndex_relativeUnitFiltration_eq`: the same for \(U^1(\mathfrak B_i)\) and \(\mathfrak Q_i\);
- `relIndex_simpleHGroup_simpleJGroup`: \([J^1 : H^1] = [\mathfrak J^1 : \mathfrak h^1]\);
- `groupIndexRatio_simpleJGroup_eq` and `groupIndexRatio_relativeUnitFiltration_eq`: the
  generalized group indices equal the generalized lattice indices.

The membership lemmas `mem_simpleJGroup_one_iff`,
`mem_simpleHGroup_one_iff` and `mem_relativeUnitFiltration_iff` supply the deep subgroups and the
membership criteria.

## The dimension comparison

`dimension_mul_groupIndexRatio_eq` assumes the stratum group properties. Let \([\mathfrak A_i, n_i,
0, \beta]\), \(i = 1, 2\), be simple strata with the same element, and let \(d_i\) be natural
numbers with \(d_i^2 = [J^1_i : H^1_i]\). By Bushnell–Kutzko (5.1.1), the dimension of a Heisenberg
representation of \(J^1(\beta, \mathfrak A_i)\) is such a number. The theorem proves
\[
d_1\,(U^1(\mathfrak B_1) : U^1(\mathfrak B_2)) = d_2\,(J^1(\beta,\mathfrak A_1) : J^1(\beta,\mathfrak A_2)).
\]

The proof converts all group indices to lattice indices. It writes
\((\mathfrak J^1_1 : \mathfrak J^1_2) = (\mathfrak h^1_1 : \mathfrak h^1_2)\,[\mathfrak J^1_1 : \mathfrak h^1_1] /
[\mathfrak J^1_2 : \mathfrak h^1_2]\) by computing both ratios over \(\mathfrak h^1_1 \cap \mathfrak h^1_2\). With
the lattice identity this gives \((d_2 (\mathfrak J^1_1 : \mathfrak J^1_2))^2 = (d_1 (\mathfrak Q_1 :
\mathfrak Q_2))^2\), and both sides are nonnegative. This is the computation of printed p. 160,
with measures replaced by indices.

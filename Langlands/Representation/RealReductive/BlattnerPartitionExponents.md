# Weight multiplicities of bases indexed by root exponents

Suppose a finite family $r_i$ restricts to a bijection from an index subset
$S$ onto a set of roots $P$. The allowed exponents $e$ are nonnegative
integers supported in $S$. The equivalence `exponentPartitionEquiv` identifies
those of total weight $x$ with the multiset partitions of $x$ using $P$.
It repeats $r_i$ exactly $e_i$ times, and the inverse counts occurrences on
$S$ and sets all other coordinates to zero. Bijectivity on $S$ ensures that
no allowed indices with the same root contribute to a single count.

For an arbitrary weight basis, `finite_weight_fibre` proves that a finite
fibre of its weight function counts the dimension of the corresponding
simultaneous weight space. Expand a weight vector using the finite support of
its coordinates. The coordinate vanishing argument from `CartanModuleWeights`
leaves only vectors in the specified fibre. These span the weight space and
inherit linear independence from the whole basis.

Combining these constructions gives `exponent_weight_formula`. For a basis
indexed by the allowed exponents with weights $\nu+\sum_i e_i r_i$, the
weight space at $\chi$ has dimension equal to the number of partitions of
$\chi-\nu$ using $P$. Finiteness follows from `finite_partitions` for a
finite $P$ and a real additive functional positive on it. This formulation
isolates the counting argument for a PBW basis from the construction of the
basis itself.

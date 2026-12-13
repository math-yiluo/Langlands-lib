# Triangular factorization in the first principal congruence subgroup

For an integral invertible matrix $a$ reducing to the identity,
`exists_upper_lower_of_reduction_one` gives $a=u l$ with $u$ integral
upper unipotent and $l$ invertible over the valuation ring and lower triangular.
This is the elimination step needed to evaluate a spherical function on the
kernel of reduction.

Each diagonal entry has valuation one in multiplicative notation since its
residue is nonzero. The row operation `clearAbove` adds to each row $i<j$
row $j$ multiplied by $-a_{ij}/a_{jj}$. These multipliers have zero residue,
so the operation reduces to the identity and the next pivot remains a unit.
Clearing columns from the last toward the first preserves the zeros above the
diagonal in later columns. The product of the operations is upper unipotent.
Its inverse gives $u$ and the resulting matrix gives $l$.

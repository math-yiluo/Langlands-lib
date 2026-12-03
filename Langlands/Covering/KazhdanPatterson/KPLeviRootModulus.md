# Root product identity for surviving orbits

`leviRadical_entryProduct_balance` is the finite product identity
behind normalized induction from the target intersection.
It works with weights \(f(a,b)\) in a commutative group satisfying
\(f(b,a)=f(a,b)^{-1}\). For Haar moduli the weights are the
normalized absolute values of \(t_a/t_b\) on a diagonal.

For a minimal permutation \(w\) carrying each source block into a
target block, reindex the source radical entries by \(w\).
The target radical entries separate into the orbit stabilizer
entries and the entries whose reindexed source blocks occur in
reverse order. The reindexed source radical comprises the radical
of the refined target parabolic, the orbit stabilizer entries, and
the transposes of those reverse-order entries. The transpose
weights cancel the reverse-order weights. The product for the two
original radicals is thus the product for the refined target
radical times the square of the product for the orbit stabilizer.
This is the diagonal calculation used in
[Modulus balance on an orbit preserving the source Levi](KPLeviModulusBalance.md).

# Compact lifting of semisimple conjugates

`compact_semisimple_conjugators` is the group version of the argument of `CartanClosedOrbit`, using `SemisimpleConjugationCoordinates`. In an exponential linear Lie group, fix an element $s$ killed by a separable real polynomial. Its conjugates in a compact set can all be obtained using a compact set of conjugators.

At each root $u$ in the group, the range and kernel of $\operatorname{Ad}(u^{-1})-1$ are complementary. Indeed the kernel centralizes $u$ and the range lies in the range of the ambient commutator with $u$. These are disjoint by `isCompl_centralizer_range_adjoint`, as left multiplication by $u$ is semisimple. The local conjugation chart now takes each nearby root into the commutant using a conjugator in a fixed compact identity neighbourhood. The isolation lemma for commuting roots identifies that representative with $u$.

Intersect the given compact set with the closed root locus. Cover this intersection by finitely many of the chart neighbourhoods. When the centre of a chart is conjugate to $s$, compose one fixed conjugator with the compact family just constructed. Otherwise that chart contributes no conjugates. Taking the finite union proves the bound.

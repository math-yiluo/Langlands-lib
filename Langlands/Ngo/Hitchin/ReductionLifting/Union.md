# Gluing on a disjoint union of refinements

Suppose two open summands cover a refinement and have disjoint images. For a point of the refinement, the sieve where it lands in a specified summand locally is covering, by pulling back the two open immersions. On a nonempty test scheme a factorization through a single summand is unique. On an empty one any two morphisms to the group agree.

Apply fppf sheaf gluing to the universal pair, using the intersection of the two covering sieves. The local values supplied by `Bridge.mixed` are unique and natural, and the glued transition has those values on all pairs factoring through specified summands. To check the cocycle law use the analogous intersection of three covering sieves, then apply `Bridge.mixed_law`. The two prescribed values can be checked on pairs because the vanishing of the ideal is stable under precomposition. This gives `Partition.solve_union`.

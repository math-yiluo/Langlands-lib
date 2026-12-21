# Scalar classes in the rank-two singular sum

For a field $K$, `scalarClass` takes $a\in K^\times$ to the conjugacy class of $aI_2$. This is a singleton by centrality. The scalar map is injective, and the diagonal regularity criterion `kp_isRegularSemisimple_diagonalUnits_iff` excludes the repeated pair $(a,a)$ from regular semisimple classes.

For a finite set of classes $L$, `scalarIndices` is the preimage of $L$ under this map. The complementary set `nonscalarSingularClasses` consists of the singular classes of $L$ outside the scalar image. The finite sum identity `sum_singularClasses` partitions `singularClasses` and reindexes its scalar part by the entries. `tsum_scalarClass` reduces a sum over the elements of one scalar class to one evaluation.

Over a number field the rational embedding into the adeles takes a scalar to a scalar, which still commutes with the entire determinant-norm-one group. Consequently `rationalClassKernel_scalar` gives the constant kernel $F(aI_2)$ in norm-one coordinates. Its period on a window $A$ is $\nu.\mathrm{real}(A)\,F(aI_2)$ by `rationalClassPeriod_scalar`, using the real-valued measure convention. `mem_ordinary_scalarIndices` identifies the finite scalar support for an ordinary compactly supported continuous test with the set of entries where this evaluation is nonzero.

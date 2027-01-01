# The diagonal of the embedded unitary subgroup

`Triple.torusValue` is the entry function of the extended rank-one torus. For $z\in\mathbb C^\times$, its values at $i,j,r(i)$ are
$$
z,\qquad \bar z/z,\qquad 1/\bar z,
$$
and it is one outside the triple. This is an internal calculation for the compact character and split height in `CoordinateChart`.

For a matrix $A$, `push_entry` computes the entry of its linear inclusion at two slots as $A_{ab}$ multiplied by the signs of the two columns. Outside the three rows or columns the inclusion vanishes. The signs cancel on diagonal entries. Applying these formulas to $A-1$ and adding the ambient identity proves the diagonal extension rule, hence `hom_m` by the defining entries of `SU21.m`.

For $|z|=1$, conjugation equals inversion, so the outer entries are both $z$ and the middle one is $z^{-2}$. `hom_compact` obtains the matrix product of the compact coordinate at $i$ evaluated at $z$ and the coordinate at $j$ evaluated at $z^{-1}$. The latter coordinate counts the fixed index twice. Separately, `compact` gives membership in the maximal compact subgroup for the whole compact block, using the ordinary unitarity criterion.

For $z=e^t$ real and positive the three entries are $e^t,1,e^{-t}$. The diagonal exponential formula gives `hom_split` with differential $e_i-e_{r(i)}$ in cocharacter notation. For a split-part element with that matrix, `split_part` uses compatibility of the group exponential with the matrix representation to give the equality in the group.

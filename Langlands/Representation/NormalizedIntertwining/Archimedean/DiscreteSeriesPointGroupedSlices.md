# Grouped compact slices of a contiguous refinement

The grouping of inducing blocks used in Mœglin–Waldspurger, Lemma I.8(ii),
requires the outer Levi slices of a flattened induction to belong to the product
span of the inner inductions. `groupedCompactSlices` takes a \(K\)-finite vector
in the flattened induction of a contiguous refinement at \(s_i+v_{ij}\), with
\(s_i\) complex and \(v_{ij}\) real. It assumes a smooth compact Iwasawa factor
for each coarse block and admissibility of its \(K_i\)-finite inner induction
at \(v_{ij}\). At every compact point the slice lies in the span of products
of these inner induced functions.

At the compact identity, insertion of a unitary matrix into one coarse block
matches right translation in that partial slice. The finite-dimensional span of
the flattened vector's orbit under the compact group of the chosen block is a
common source for all partial slice maps in that block variable. Admissibility
bounds the span of their values there. Applying `LeviTensor.mem_leviSpan_of_partial` over the coarse
blocks puts the full slice in the span of products of inner induced functions.
For any compact base point, right translation reduces the assertion to the slice
at the identity.

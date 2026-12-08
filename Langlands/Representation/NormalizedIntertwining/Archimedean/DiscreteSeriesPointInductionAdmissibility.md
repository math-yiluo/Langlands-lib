# Admissibility and grouped compact slices

`inducedAdmissibilityFor_of_partialEvaluations` proves admissibility of normalized block induction
over an `RCLike` field from admissibility of the inducing blocks. An
intertwiner from a finite-dimensional continuous compact representation is
determined by the Levi slices at the compact identity of its images. Indeed,
compact equivariance recovers all compact slices from those at the identity,
and Iwasawa decomposition recovers the induced functions from their compact
slices.

Restrict the source compact representation to each block's compact group and
vary one Levi coordinate of the slice at the identity. This gives an
intertwiner into the compact-finite space of that block. By admissibility, the
values of all these intertwiners on a fixed basis vector belong to a common
finite-dimensional space. Summing over the basis gives a uniform bound in each
block variable. Product interpolation puts all the full slices in the span of
products of these bounded spaces, a finite-dimensional space. Evaluation at
the identity thus embeds the original intertwiner space into a finite-dimensional
space of linear maps.

`GroupedAdmissibleCompactSlicesStatement` applies this result to a contiguous
refinement with a smooth compact Iwasawa factor on each coarse block and
admissibility of every fine inducing block. For complex outer parameters \(s_i\)
and real inner exponents \(v_{ij}\), every \(K\)-finite vector in the flattened
induction at \(s_i+v_{ij}\) has outer Levi slices at every compact point in the
span of products of \(K_i\)-finite inner induced functions at \(v_{ij}\).
This gives the compact slice membership needed for the regrouping in
Mœglin–Waldspurger, Lemma I.8(ii).

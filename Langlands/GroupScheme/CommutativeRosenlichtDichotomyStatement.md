# Rosenlicht's dichotomy for smooth connected commutative field groups

`CommutativeRosenlichtDichotomyStatement` says that a nonproper smooth
connected commutative group scheme of finite type over an algebraically
closed field contains a smooth connected affine closed subgroup of positive
dimension. The positive dimension is recorded by a smooth structure morphism
of constant relative dimension `d + 1`. Closedness refers to the underlying
scheme morphism of the subgroup inclusion. The locally finite type condition
on the source follows from smoothness, and quasi-compactness is assumed.

Milne's *Algebraic Groups*, 2022 corrected reprint, Proposition 8.25, printed
p. 153 and one-based PDF p. 164, gives the proper-or-positive-dimensional-affine
subgroup dichotomy for group varieties over algebraically closed fields.
Specialize it to commutative groups and take the reduced identity component
of the affine subgroup. Reduction preserves the underlying space. Over a
perfect field the reduction is an algebraic subgroup by Corollary 1.39,
printed p. 18, and it is smooth because a geometrically reduced algebraic
group is smooth, Proposition 1.28, printed p. 14. Translation identifies
the dimensions of the components, so the identity component has positive
dimension. Closedness, affineness and smoothness of this identity component
follow from the structure of components of a smooth field group. Proposition
8.25 concerns a subgroup of the original group, as does the Lean statement.

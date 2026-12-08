# The Weyl representative collecting terminal pieces

Fix a positive width `d` and an ordered block shape in which every block has
size at least `d`. The terminal refinement splits the last `d` coordinates
from each block. A block of size `d` has a single refinement block. When both
the prefixes and the terminal pieces have positive total size, the collection
shape has those two totals as its ordered sizes.

The destination label of a coordinate is zero in a prefix and one in a
terminal piece. It is monotone on each source block. The two fibers have the
required cardinalities by counting in the source block coordinates, so the
labeling determines a minimal Weyl representative. Two coordinates belong
to one flattened refinement block exactly when they belong to the same
source block and have the same destination label. At adjacent coordinates
this identifies the source intersection roots with the roots of the
terminal refinement.

This is the block geometry for the common-endpoint Jacquet computation.
The source and target block intersections give the relative Jacquet and
induction in the geometric filtration of Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Proposition 5.7,
p. 1071. For the common-endpoint use, see Mínguez and Sécherre,
*Représentations lisses modulo ℓ de GL(m,D)*, §7.3.3, pp. 853–854.

# Galois equivariance of the fixed-point map

Prasad–Yu §1.9.3 uses Galois equivariance of the fixed-point map over the
maximal unramified extension when passing to the local field.

`MaximalUnramified.IsFixedPointEmbedding.eq_of_affineCharts` uses the
uniqueness argument of Kaletha–Prasad Theorem 12.7.1. A vertex
one-stabilizer has singleton fixed locus. Equivariance and the image
condition therefore force two maps to agree on vertices. If two affine
chart formulas agree at the endpoints of a segment, the segment
comparison in the ambient building gives agreement on the entire
segment. The convex hull of each closed facet's vertices then gives
agreement throughout the source apartment.

`MaximalUnramified.fixedPointEmbedding_galoisEquivariant` composes the
embedding with inverse coefficient action on the source and coefficient
action on the target. Naturality of coefficient conjugation gives
equivariance on rational points. Commutation of the two target actions
preserves the fixed locus, and the affine maps on translated apartments
compose. The uniqueness lemma then identifies the two maps.

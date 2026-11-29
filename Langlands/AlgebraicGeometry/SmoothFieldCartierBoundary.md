# Smooth field compactifications with Cartier boundary

`smoothFieldCartierBoundaryCompactification` constructs a proper integral
normal compactification of a smooth connected separated quasi-compact
scheme over a field. It supplies an invertible ideal whose support is the
complement of the original dense open immersion.

Starting with a normal compactification, the construction blows up the
vanishing ideal of its closed boundary. The blow-up is an isomorphism over
the original open, and the extended ideal is invertible. Relative
normalization in the original open is finite, and normalization commutes
with restriction to that open. The boundary ideal stays invertible under
the dominant affine normalization morphism because the local generators
stay nonzero in the integral affine charts.

The principal ideal theorem shows that every boundary point lies in the
closure of a height-one boundary point. The boundary is nonempty when
the original structure morphism fails to be proper, so in that case
there is a height-one boundary point.

The blow-up and normalization are the preliminary operations in Milne,
*A Proof of the Barsotti–Chevalley Theorem on Algebraic Groups*, §4,
proof of Proposition 4.1.

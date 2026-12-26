# Extending sections in standard smooth coordinates

`FrameCoordinates.extend_standard` is a local step in extending a frame
along a closed mark. Let $D\to T$ be a closed immersion with $T$ affine,
and let $T$ map to $\operatorname{Spec} R$. A map from $D$ into a standard
smooth affine $R$-scheme extends to an étale neighbourhood $P\to T$ in
the sense that there is a specified map $D\to P$ over $T$ along which the
extension recovers the original map.

Use standard smoothness to factor the algebra map through a polynomial
algebra with the second map étale. Lift the images of the variables using
surjectivity on global sections for the closed immersion. Polynomial
evaluation yields an extension of the map to affine space. Pulling back
the étale chart along this extension gives $P$, and the two compatible
maps from $D$ give the specified lift by the pullback property.

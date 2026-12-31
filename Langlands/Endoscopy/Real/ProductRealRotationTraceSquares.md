# The square of a twisted rotation

The outer involution in `compactReflection` inverts the distinguished coordinate and fixes the ordinary ones. Thus the torus part of the square is $u\,\theta(u)$. It has distinguished coordinate $1$ and ordinary coordinates $u_i^2$.

`squareSimpleCoordinates` requires the **twisted** spectrum on the tuple $u^2$ to be simple. This suffices for **ordinary** regularity of $u\,\theta(u)$ in even orthogonal type. In particular, the two occurrences of the eigenvalue $1$ on the distinguished plane are allowed in this ordinary test.

* `dense_squareSimpleCoordinates` pulls back `dense_simpleCoordinates` by squaring. Taking half an argument on each circle proves surjectivity. The open mapping theorem for continuous group homomorphisms applies to the compact torus. Continuity also gives openness of the resulting set.
* `dense_nonzeroCoordinates_square` intersects this set with the open dense set from `dense_nonzeroCoordinates_iff` for a strictly decreasing positive weight and the two sign compatibility conditions.
* `injective_traceCoord_twistedSquare` uses `pair` to show that equal traces imply equal or inverse coordinates. The simple twisted spectrum separates each ordinary coordinate from $1$ and from the others and their inverses. Hence the traces distinguish all planes.
* `denominator_twistedSquare` applies the Vandermonde determinant criterion after any reordering of the planes. The additional product of skew factors has exponent zero in even dimension.

# Chamber coordinates of the full orthogonal group and its special subgroup

Let the orthogonal degree be $2(m+1)$. The linear equivalence `axes` takes the standard space of `EvenOrthogonal.full m 1` to the axes indexed by `Index s × Bool`. It uses `pairCoordinates` in chamber order, then separates the two entries in each pair using the inverse of `axisPairs`.

The matrix of the original bilinear pairing becomes `axisForm`. Indeed, applying this matrix exchanges the axes. The dot product after this exchange is a sum of cross terms. Reindexing by `chamberOrder` gives the ordinary hyperbolic pairs together with the pair $(x+y,x-y)$ for the last two coordinates. This last pair produces the coefficients $2$ and $-2$ of the original form.

`fullMatrix` conjugates the linear action by `axes` and takes its matrix. It is an injective homomorphism and preserves determinants. The bilinear form identity recovers the equation $A^t J A=J$ with $J$ equal to `axisForm`. Conversely, this equation implies invertibility by taking determinants, since $J$ has determinant $(-1)^{m+1}$. Transporting the resulting linear equivalence back through `axes` gives an element of the full group. Thus `range_fullMatrix` gives all isometries of $J$. Restriction to the kernel of the determinant gives `dualMatrix`, whose image `range_dualMatrix` is exactly the determinant-one isometries.

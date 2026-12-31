# Dense nonvanishing on the compact elliptic torus

`nonzeroCoordinates t b y` consists of tuples with simple twisted spectrum at which the entry for signs $t,y$ and weight $b$ is nonzero. This is open by `isOpen_simpleCoordinates` and continuity of `twistedEntry` on that subtype.

`dense_simpleCoordinates` first separates each pair of ordinary coordinates and also each coordinate from the inverse of every coordinate, including itself. An equality on an open set would make the two evaluation characters equal everywhere by `eq_characters_of_eventuallyEq`. Placing the imaginary unit in just one coordinate distinguishes the characters. Intersect these finitely many open dense conditions and apply `EllipticDenominator.product_ne_zero_iff` by checking each factor of the product.

For strictly decreasing positive integral weights $k$, use the shifted weight $b=\operatorname{stableWeight}(k)-\operatorname{torusRho}(m)$. By `dense_nonzeroCoordinates_iff`, the open set above is dense precisely when the signs agree on the distinguished plane and the total numbers of positive planes agree. These conditions characterize the assignments reached by a signed order. In their absence the defining sum is identically zero. When they hold, intersect the dense nonzero set from `dense_twistedNumerator_ne_iff` with the open dense simple locus. The formula `twistedEntry_mul_twistedDenominator` forces the entry to be nonzero on that intersection.

The topology used here is the product topology of the compact circles. A measure statement on a conjugacy saturation in the real orthogonal group requires a further argument.

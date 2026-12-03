# Completed cuspidal pair nonvanishing near the right boundary

For cuspidal realizations trivial on the positive split centre, the completed
pair has no zero on `Re s = 1`. The partial pair nonvanishing theorem gives
nonpositive meromorphic order for the partial continuation. Its germ is the
product of the completed continuation with the entire denominators of the
omitted local factors. The order of that product is the sum of the two orders.
Since the entire product has nonnegative order, the completed continuation
also has nonpositive order on the boundary line.

The completed pair has finite meromorphic order at every point by the identity
theorem and its nonvanishing on `Re s > 1`. Its reciprocal in meromorphic normal
form is therefore analytic precisely at the points where the completed pair
has nonpositive order. The part of `Re s = 1` with `|Im s| ≤ B` is compact and in
this open analyticity set. A uniform neighbourhood contains a strip of positive
width immediately to the left of the bounded part of the line.
`HasRightNonvanishingStrip` combines this strip with the right half-plane for
the same ordinate bound. At poles the assertion uses meromorphic orders.

Mœglin–Waldspurger choose such a strip in the second condition on the width
in §III.2 and use it to eliminate zeros of denominators after telescoping
inter-interval factors. The partial pair input is Shahidi's boundary
nonvanishing as proved in
`Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingUniverseZeroProof`.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
Section III.2 (2), p. 651 (PDF p. 48), and the denominator calculation
following (3) and (4), pp. 652–653 (PDF pp. 49–50).

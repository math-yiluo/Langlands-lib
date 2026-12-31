# Independence of the Weyl entries on the locus of simple squares

Let $k$ be a strictly decreasing list of positive integers and put $\beta=\operatorname{stableWeight}(k)-\rho$ with natural number subtraction. For a rotation model and complex chart, with the group isomorphism continuous in both directions, `squareEntry` restricts the regular Weyl entry at $\beta$ to `squareLocus`. This consists of points admitting simple coordinates whose squares are still simple. As $y$ ranges over assignments with the prescribed count of positive planes, `linearIndependent_squareEntry` proves that the resulting complex functions are linearly independent.

## Extracting one coefficient

Let $t$ be one allowed assignment of signs. Suppose a combination with coefficients $c_y$ vanishes for the twisted entries in the chart with signs $t$, on a neighborhood of simple coordinates. Multiply by the common twisted denominator and cancel the common power of $-1$. The expansion `twistedEntry_mul_twistedDenominator` gives a combination of `twistedWave` characters. The coefficient of signed order $w$ is

$$
\sum_{y\, :\, w.\mathrm{pullSigns}(t)=y} c_y\,\operatorname{twistedOrientation}(w)^{-1}.
$$

The characters are distinct by strict decrease and positivity. Their independence on a neighborhood forces each coefficient to vanish. Taking the identity permutation with no flips gives $c_t=0$ since its orientation is nonzero. This proves `coefficient_eq_zero_of_sum_twistedEntry`.

## Passing to the group

For each $t$, `exists_ordered_chart` supplies a real chart, and complexification supplies the mirror. The two simple spectrum conditions hold simultaneously on a nonempty open set by openness and density. Multiplying rotations in this set by the mirror and using the inverse of `negativeCoset` produces points of `squareLocus`. At those points `regularEntry_eq` gives the chart values since $\beta$ vanishes at the distinguished index. A relation among the restrictions therefore has coefficient zero at every $t$. The calculation concerns the explicit Weyl entries and makes no identification with characters of lifts.

# Inversion on genuine and auxiliary product tests

Take the real product presentations of `RealProductComparison` over a
number field with finitely many selected real places. Assume nonsquare
radicand at each selected place. For the auxiliary presentation assume
that each character $ρ_i$ on quadratic units is smooth in the sense of
`smoothUnits`. Let $L_q(w,y)$ be `liftedValue` for a finite sum $q$,
a finite local row $w$ in the region $W$ and a tuple of lifts $y$.
Write $y^e$ for `invertLifts e y`, which inverts only the coordinates
selected by a Boolean tuple $e$.

The two inversion tests for `LiftedInvariance` are

* $L_q(w,y^e)=L_q(w,y)$ on the genuine root covers,
* $L_q(w,y^e)\prod_{i:e_i}ρ_i(y_i)^2=L_q(w,y)$ on auxiliary units.

Both tests quantify over every $w,y,e$. The second multiplier is
`inversionTwist`. These equivalences apply to arbitrary finite sums in
the indicated presentation, allowing cancellation between products.
Under the additional hypotheses of `exists_liftedAgreement_iff` in
`RealProductLiftedImage` they characterize the transfer image. Those
hypotheses include a nonempty real selection, a global nonsquare, an open
region, real Haar measures on the groups and tori, nonzero real parameters
and lifts projecting to the prescribed regular rows.

## Derivation and comparison

For a surjective projection commuting with inversion,
`liftedInvariance_iff_invert` reduces the test to the ordinary torus by
cancelling a multiplier $k(e,y)$ satisfying $u(y^e)k(e,y)=u(y)$ for the
product weight $u$. A section of the root projection and surjectivity
of the Hilbert map supply surjectivity in the two cases. On the root
cover `liftSign_sq` gives invariance of the sign under inversion. On
auxiliary units the inverted character times its original square is the
original character. This extends the single-place formulas of
`RealComparisonTests` to evaluated sums.

`comparePair` uses `realTestComparison` coordinatewise and preserves the
finite test. `descendPair_compare` proves that descending after comparison
gives the same ordinary pair. Pushing forward the sum therefore preserves
`LiftedInvariance` and agreement with any given source sum by
`liftedInvariance_compare` and `liftedAgreement_compare`. For the latter,
the two selections of lifts can be made independently provided each
projects to the same prescribed row. This equality of matching conditions
uses only measures on both sides and does not require the Haar property.

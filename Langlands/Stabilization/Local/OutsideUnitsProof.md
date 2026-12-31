# Proof of the sign of the outside coefficient

The theorem `OutsideUnits.outsideUnits` proves `OutsideUnits.Statement`
for the final coefficient in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed p. 1240, following (1). The sum there is the
case in which every weight is one.

For a single class `B`, assume `UnitMass.Statement` and
`Weighted.SourceStabilityLaws`. At each place outside the level, right
multiplication by the origin of the twisted unit carries the compact
open subgroup onto the coset. The coset is therefore compact and open,
so the local volume formula applies with the given stability laws.
Thus `B.factor v` is the complex image of the nonnegative real
`B.volume v`, which is positive exactly when the stable class meets
the coset.

By the normalization hypothesis `B.Restricted` the places with volume
different from one form a finite set. The embedding of the reals in
the complex numbers commutes with the product over this set, giving
`B.outside = (B.mass : ℂ)`. Outside it the complex factors also equal
one, so the finite partial products are constant once their index sets
contain this set. This proves `HasProd B.factor B.outside` even if a
factor vanishes.

Every volume is nonnegative. If the product is positive, each volume
on the finite set must be nonzero, and every other volume is one.
Conversely, if every stable class meets its coset then all the factors
in the finite product are positive. Membership of the given localized
points suffices by the last assertion of the local result.

For the finite sum, apply the single-class result to each index in
the sum, using the normalization hypothesis at that index. Commute
the complex embedding with the sum and with multiplication by each
weight. Nonnegative weights give nonnegative real summands. The
specified unramified class has positive weight and positive mass,
so its summand is strictly positive. The resulting real sum is
positive, so its complex image is nonzero.

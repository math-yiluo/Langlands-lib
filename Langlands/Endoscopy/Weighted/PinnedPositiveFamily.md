# The positive subgroup factor in the pinned expansion

The group measure of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §2.8, enters the descent of §§4.4 and 5.3–5.4 through
the connected centralizer. Let \(b>0\) be the mass of its positive
subgroup and \(T\) the common realization in `PositiveAmbient`. Write
\(c(T)\) for the index of the positive subgroup in the largest compact.

`PinnedPositiveFamily` takes the original ambient formula and the
pinned data for the row with stabilizer measures divided by \(c(T)b\).
It uses the chart and ambient integrals obtained from `PositiveAmbient`
and keeps the barred Lie rows in the standard compact convention.
`normalized` constructs the pinned standard family. The scaling of
the transferred sum then gives `transferred` for the original row,
with multiplier `factor` equal to the normalized covering average
divided by \(c(T)b\).

For a surviving twist \(y\), choose any refined class as in `TwistTori`.
Let \(V_y\) and \(W_y\) denote the lower and upper stabilizer tori, and
\(Z_y\) the central torus of the product covering. The Jordan point
identifies the lower stabilizer with the moved connected centralizer.
The inverse of the conjugation in `SurvivingClasses.shift` takes it to
the original one. Composing with the original torus chart gives a
topological group isomorphism \(V_y(F)\simeq T(F)\).
`LieSumData.compactOrder_equiv` identifies their compact indices by
pulling back both subgroups through this isomorphism. Thus `lower_order`
gives \(c(V_y)=c(T)\), independently of the class.

By `TwistTori.ratio` the reciprocal covering mass is
\(c(V_y)/(c(Z_y)c(W_y))\). Cancelling the lower index separately
in each term and summing proves `factor_positive`
\[
 b\,\mathrm{factor}=\frac{1}{n}\sum_y\frac{1}{c(Z_y)c(W_y)}.
\]
This formula requires the stated geometric and measure data. The
upper indices may depend on the twist.

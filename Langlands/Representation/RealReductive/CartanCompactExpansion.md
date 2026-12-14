# Continuing signed numerators along a compact normal

This gives the compact-side continuation step for descent in the Weyl numerator argument of Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 434–436 and 462. It is a conditional deduction from the sign conclusion on the given Cartan.

`HasCartanRateSigns` requires numerator expansions at all regular elements fixing the Cartan pointwise. At each regular $k\exp d$ with $k$ compact it additionally asks for an expansion with nonpositive translated rates on the entire closed chamber defined by the fixed real roots positive at $d$.

Given a wall chart at $b=k\exp d$ with compact normal $N$, move a small positive distance $s$ along the normal. The displaced point is regular. It equals $m\exp d$ with compact $m=k\exp(sN)$ since the two Cartan directions commute. Real roots vanish on the compact direction, so the fixed real roots and their chamber inequalities are unchanged. Apply the assumed signs at this regular point. Rewriting the coefficients in coordinates based at $b$ preserves vanishing, and continuation in the positive half-chart proves `HasCartanRateSigns.compact_expansion` with the original chamber inequalities.

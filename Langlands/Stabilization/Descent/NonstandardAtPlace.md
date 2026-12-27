# The scale condition at a completion

In Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.5.6, pp. 697–699, and VII.9.1, p. 923, the
values of $b$ must be units outside $V$. `NonstandardAtPlaceStatement`
translates this condition to the local triple and its character
lattices.

`Specialization` relates the global triple to a triple over $F_v$
by a common embedding $\overline F\to\overline{F_v}$ over $F$ and
the identifications of groups and tori in
[NonstandardLocalization](NonstandardLocalization.md). It requires
agreement on the integral coroots and commutation of the rational
cocharacter square. It follows that the two signed-root matchings
and scales agree under the chosen bijections, at any place.

For a finite place $w$ over $p$, a rational $b$ maps to a unit of
the valuation ring of $F_w$ exactly when $p$ divides neither the
absolute numerator nor the denominator of $b$ in lowest terms.
Thus for $w$ outside a set satisfying `GoodPlaces`, each local
scale is positive and satisfies `RatPrimeUnit`. The local rational
pullback identifies the $\mathbb Z_p$-spans of the two character
lattices in the first $\mathbb Q_p$-space (`LatticeCompatible`).
This implication uses no additional lower bound on $p$.

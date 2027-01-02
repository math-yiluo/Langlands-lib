# Rational placement and relevance of an embedded endoscopic Levi

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue I*,
I.3.4, pp. 62–63, impose two conditions on a relevant Levi of an endoscopic
datum. The commutants must correspond to a rational twisted Levi and the
resulting smaller datum must be relevant. `ReverseEndoscopyStatement`
expresses this construction using the embedded indices of `DatumLevi`
before taking the equivalence classes used in I.4.11, p. 95.

Work over a characteristic-zero field with the pinning and Weil map
of the triplet, finite Weil descent and dense Weil image. One ambient
matrix chart accommodates every rational Levi space. A `RationalLeviChart`
records such a space, pinnings and its dual inclusion. Each chart has a
Levi triplet with the induced automorphism and a representative over
each ambient representative having the same matrix cocycle.

At any initial representative, pass to the actual cocycle of the datum,
keeping its extension and parameter and reindexing the embedded Levis by
a bijection preserving their extensions. For a fixed original index $I$,
chart $P$ and conjugator $x$, placement means that $x$ carries both
reverse commutants onto the group and twisted space of the chart.
This is equivalent to existence of a `Recovery` at the new reference.
The latter records the conjugated datum, its elliptic restriction with
product at one, and a simultaneous realization with comparison of the two
spaces. Two recoveries at $x,y$ yield equivalent embedded pairs by
$yx^{-1}$. The set of all such equivalences is
 $\operatorname{Aut}(Z)yx^{-1}$ for target $Z$.

`RelevantIn` asks for a recovery with a rational strongly regular pair
for the smaller datum. Equivalently, some recovery has a common pair and
a relevant ambient space. Its negation separates absence of any rational
placement of $I$ from the case where placement exists but every recovery
lacks a common pair. This criterion is existential over realizations. It
does not assert that relevance is constant across arbitrary choices of
realization or give a criterion using a minimal parabolic.

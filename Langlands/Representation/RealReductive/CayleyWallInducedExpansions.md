# Cartan expansions for induction at a Cayley wall

Let $h$ be a theta-stable Cartan and let $Q$ have split part equal to the
noncompact part of $h$. The linear equivalence `attachedCartanSplitting`
identifies the direct sum of this split part and the compact Cartan of the
zero Levi with $h$ by addition. Indeed, `exists_cartan_sum` constructs a
Cartan from the two summands. The inclusion of the compact summand and the
hypothesis on the split part place that Cartan in $h$. Equal Cartan
dimensions give equality.

Suppose the inverse Cayley Cartan is compact. Fix a positive system there
and a form $\lambda$ vanishing on the inverse Cayley normal.
`inducesCartanCharacter_wallLevi` identifies the ambient infinitesimal
character obtained by induction with zero split exponent. By
`splitWallParameter_character` it suffices to use the Cayley transport of
$\lambda$ on $h$. The split part is the coroot line and the transported
form takes the value $-i$ times the normal value on that coroot. It
therefore vanishes on the split part. Its restriction via the compact
inclusion is the defining wall Levi form. The comparison now follows from
`IsCartanLeviSplitting.inducesCartanCharacter`.

For connected real points, `hasPolynomialCartanExpansions_of_wallLeviSeries`
applies this comparison to basic induction data at exponent zero with
an irreducible discrete series satisfying `IsWallLeviSeries` and finite
wall extension quotient. Given a regular character function for the
induction at trivial split character, its pullback to the full group has
simple exponential Cartan expansions at the compact infinitesimal
character of $\lambda$ and a polynomial Weyl bound. The proof obtains a
regular character of the zero Levi discrete series, supplies its germs
from `CayleyLeviExponentialGerms`, and applies the transfer theorem in
`InducedCartanExpansions`.

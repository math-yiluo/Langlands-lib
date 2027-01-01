# Simultaneous rank-one lifts of both signs

`LateCMSignedStatement` gives a rank-one construction for the auxiliary
characters in Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, Proposition 8.3.1(ii)(b), p. 237. It is derived
from the selected-slot prescription `LateCMSelectedStatement` and the
quadratic character calculation `LateCMBaseStatement`.

Fix a totally real number field $K$, a totally complex quadratic extension
$E/K$, compactness of the additive adelic quotient of $E$, and auxiliary
places as in `Late.Places`. Each parent $i$ has $m_i$ slots and a sign
$s_i$ with $s_i^2=1$. The conclusion first supplies a character $\eta$ of
$K$ with the global norm kernel and a whole family `Late.CMFamilyAt` of
local characters at each auxiliary place. Thus the local Weil comparisons
and the separation conditions are shared before any slots are chosen.

Choose a finite indexed list of slots, allowing repetitions. Take a finite
set $T$ of nonsplit finite places disjoint from the auxiliary set and
covering ramification in $E/K$. More precisely, every place outside $T$
has an unramified place above it. At each $p\in T$ prescribe a continuous
character of the multiplicative group of the unique upper completion for
each index. `Late.CMRestrictionAt` asks that its restriction to $K_p^\times$
be trivial for positive sign and have kernel exactly the local norm image
for negative sign.

Then `Late.CMRealizes` gives conjugate-inverse Hecke characters of $E$
and pairwise distinct fixed classes of degree one. The characters restrict
to $1$ or $\eta$ according to sign, realize the finite prescriptions and
the selected slots, and are unramified elsewhere. For each bound $B$ and
injective ordering at each infinite place, any matching complex parameters
have exponent zero and weights above $B$ with successive gaps greater than
$B$ in that order. The hypotheses require only local restriction tests on
the given characters. The construction concerns lines and does not assert
the existence of cuspidal lifts of higher degree.

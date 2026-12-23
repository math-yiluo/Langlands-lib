# The fixed-centre calculation for endoscopic splitting over places

`PlaceTransferStatement` isolates the coefficient calculation in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.7, (1)–(2),
pp. 1198–1199. Fix one tuple of local Levi spaces contributing to splitting,
with common real splitting determinant $d$. Fix the origins of the translates
using the parameter of the bottom endoscopic Levi. All the maps in the square
below are then written in multiplicative centre coordinates.

`CentreTranslates` records the bottom elliptic datum $M'$, with coordinates $T$
on the twisted fixed centre of its original Levi and $Z$ on the fixed centre
of $M'$. The quotients by `A` and `B s` are by the respective upper fixed
centres. The support `S` indexes elliptic upper data, with weight given by
`Coefficient.iLevi`. The natural surjection $r_s:T/A\to Z/B_s$ and the
identity of barred centre orders in `order` are inputs from VI.4.5, p. 686.
In particular this identity says that the upper order is the lower order
times $|\ker r_s|$. The same description applies locally. In applications
the local bottom is the Levi $R_v$ for which $M'_v$ is elliptic. Indeed
$M'_v$ need not be elliptic for $M_v$. The regrouping of real determinants
for changing the bottom back to $M_v$ (VI.4.5, p. 690) is separate.

In `PlaceTransfer` the original localization $q$ is surjective with finite
kernel, as for a nonzero determinant in VI.4.2, p. 678. The global support
for the chosen tuple is assumed to be the full inverse image of the product
of local supports. The endoscopic localization $q'_s$ satisfies
$$
  (\prod_v r_{v,q(s)_v})\circ q = q'_s\circ r_s.
$$
These hypotheses specify the diagram needed for the calculation. The
construction of endoscopic data from parameters and the identification of
their fixed centres are outside this statement.

The conclusions give surjectivity and finiteness of the kernel of $q'_s$,
then the equality (8) of VI.4.5, p. 689, for any finite set of places
$$
  i(s)e_s(1)=|\ker q|^{-1}\prod_v i_v(q(s)_v),
  \qquad e_s(d)=d/|\ker q'_s|.
$$
Each tuple of local translates has precisely $|\ker q|$ lifts. Thus for
local values $f_v(t_v)$ one obtains
$$
  \sum_s i(s)e_s(d)\prod_v f_v(q(s)_v)
  =d\prod_v\sum_{t_v} i_v(t_v) f_v(t_v).
$$
The last clause integrates this identity over a common measure space, allowing
the height fibre of X.4.7. It requires integrability of each product and
concludes integrability of the product of the local sums. For the application
the values are stable local invariant characters on transferred constant
terms. This calculation applies after identifying these local values on both
sides with compatible transfer factors.

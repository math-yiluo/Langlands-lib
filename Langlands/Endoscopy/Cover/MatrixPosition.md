# Recovering the classical third cocycle from relative position

`MatrixPositionStatement` relates the matrix calculation on p. 67 of
Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
to Construction 3.3.1 and the prime comparison of Proposition 4.5.1.
It uses the split classical presentation of `IsDeltaIIITwoCocycle`. The
premises are `ComparisonMatricesStatement`, `RelativeSectionsStatement`
and the relative character and Weil evaluation statements used by the latter.

Given a classical witness $c$, find matrices $c_H=j(c)c_G$ and coordinates
for both in the sense of `ChiCoordinates`. Write $r_G,r_H$ for their
χ-cochains and $m_G,m_H$ for their Tits representatives. For **any** such
coordinates consider two covered torus maps $g,h$ to the ambient matrix
L-group over $W$ with the same topologically embedded dual torus $J$.
Its matrix coordinate is $j$. Assume the following compatibilities.

* The labels satisfy $t_R/t_X=t_G/t_H$, where $t_G,t_H$ are the source
  labels of $g,h$.
* The parameter $r$ of $t_R$ has coordinates $r_G/r_H$. For the parameter
  $u_0$ of $t_X$, the untwisted matrix sections of the two maps are
  $m_Gs_0$ and $j(u_0^{-1})m_Hs_H$. Here $s_H$ is the classical split section.

Then `RealizesThirdCocycle` holds. For every $a,b$ in the analytic dual
torus there is a unique parameter $k$ for $t_R/t_X$ comparing the sections
conjugated by $J(a),J(b)$, with the endoscopic image on the left. There is
a continuous ordinary cocycle $z$ with coordinates $c$, and for all these
comparisons
$$
 k(w)u_0(w)/r(w)=(b/a)\,z(w)\,{}^{q(w)}(b/a)^{-1}.
$$
Thus the ordinary parameter agreement needed in `ParameterFibreStatement`
holds with an explicit boundary. Given an ordinary correspondence, bounded
lifts and `TorusCoverAt`, each pair of double covers representing the labels
$t_R,t_X$ has a unique relative character on their fibre product realizing
all these parameters. The construction of the two covered maps with the
assumed section formulas is outside this statement.

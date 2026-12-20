# Intermediate Levi terms of the modified chamber weight

`ChamberWeight.LeviWeightStatement` states the algebraic part of the
passage from a product of chamber families to the deformation sum.
Compare Arthur, *The local behaviour of weighted orbital integrals*, §5,
(5.5) and Lemma 5.3 on p. 248, with Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5 on p. 194 and the signed
basis formula in II.3.2 on pp. 281–282. The formulation uses the
symmetric logarithms of II.1.5 and a Euclidean model of the root spaces.
It does not construct the group heights or the vectors attached to an
orbit.

Let $a$ be the initial Levi space, $R$ the ambient roots and $x_i$ the
restriction to $a$ of $\alpha_i\in R$. A Levi above the initial Levi has
space $L\subseteq a$. Write $U_L=a\cap L^\perp$.

* `NormalSpanStatement` says that the span of any finite selection of
  the $x_i$ is $U_L$ for a unique such $L$. Indeed, its annihilator in
  $a$ is the intersection with the selected root hyperplanes. One can
  choose a point there avoiding every root hyperplane that does not
  contain the intersection. Taking the perpendicular in $a$ again
  recovers the span.
* `SignedLeviStatement` assumes positive orthogonal negative heights
  $-H$ on $a$ and $-G_L$ on each $L$, compatible by `HeightsUnder`.
  Take characters $\chi_i$, real numbers $c_i$ and $\rho_i=c_i x_i$.
  The displacement `parameters` is
  $t_i=c_i\log|\chi_i(b)-\chi_i(b)^{-1}|_F$ in the residue normalization.
  The statement equates the weight for `modified` to
  $$\sum_L r_L(b)\,v_L(G_L).$$
  Here $v_L$ is `twistedWeight` for the same ambient $R$ and $r_L$ is
  `BasisRestriction.basisSum` evaluated at $b$. The character list of
  each basis of $U_L$ from the indexed roots is assumed independent and
  drawn from the specified set. In the intended root list one takes
  one representative per opposite pair. The identity allows arbitrary
  lists satisfying the stated conditions and uses totalized logarithms.

To see the regrouping, in `SignedSegmentsStatement` discard terms of
zero Gram volume. Every remaining subset is a basis of its own span
$U_L$. The complementary projection space in `piece` is the relative
space of $L$, so `HeightsUnder` gives the same projected volume as the
weight for $G_L$. Rescaling the basis by $c_i$ multiplies Gram volume
by $\prod_i |c_i|$. The product of the signs of
$\langle x_i,\rho_i\rangle$ restores $\prod_i c_i$, including its zero
case. The empty subset contributes the original weight with coefficient
one. Each independent subset occurs once, regardless of the enumeration
used to form its logarithmic product.

The module states these consequences and contains no proof of them.

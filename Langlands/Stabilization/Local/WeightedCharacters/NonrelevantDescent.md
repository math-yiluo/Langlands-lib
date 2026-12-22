# Cancellation for a nonrelevant inducing Levi

`NonrelevantDescentStatement` gives the spectral cancellation argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.4(ii), pp. 1193–1195. Let the stable representation of $M'$ be induced
from a stable representation of $R'$, where $R'$ is no elliptic relevant
datum for a Levi space of $\tilde M$. The geometric input from vol. 1,
II.1.14 enters through the support, coefficients and auxiliary actions
below. The result is conditional on these inputs and on reduction to
elliptic inducing characters with stable descent.

## The auxiliary actions

Use the notation of II.1.14, (9)–(11) and (22), pp. 240–242 and 251–256.
For a complementary $L$, one has a finite group $Z$ of translations of
the endoscopic parameter. One must also choose lifts $(z,\rho)$ for the
comparison of the transfer normalizations via $M'$ and $L'$. On the
elliptic set the multiplier factors through a finite group $J$. Choose
representatives over $J$ and over $Z$. Write `lift` and `tag` for their
respective projections to $Z$ and $J$. The product of representatives
labelled $j,z$ thus has projections
$$
  (\operatorname{lift}(j)z, j\operatorname{tag}(z)).
$$
The two choices can be arbitrary sections. The sum uses all pairs with
multiplicity, so both projections have constant fibre size.

`AuxiliaryTwists.cusp` models the cuspidal tests with prescribed central
character on the auxiliary space $X=\tilde R'_1(F)$ supported on the
elliptic set. The operator `act j z` models the restriction of
$\iota(z')^{M,-1}\circ\iota(z',\rho)^L$ for the product lift over $z'$.
At an elliptic point $t$ it multiplies by $\chi_t(j\operatorname{tag}(z))$.
The input `separates` asks that each $\chi_t$ be nontrivial. For the case
without an ambient Levi, this is the nontrivial pairing with the inner
class on the image modulo its annihilator on pp. 252–253. In the other
case it is evaluation of the norm quotient characters at an outside point,
using the full image in (26) on p. 256. Only the multiplier identity on
the support is needed.

The first conclusion is $\sum_j \sigma\circ\mathrm{act}(j,z)=0$ on these
tests for every trace $\sigma$ and fixed $z$. If a value at each translated
datum is obtained by applying a common linear functional $F$ to the
transported trace, the sum of the values over $Z$ vanishes as well.

## The weighted sum

`NonrelevantTests` uses coordinates on the fixed centre of the dual of
$M$ modulo the ambient centre. At each elliptic translate $s$ take the
stable projection of the transferred test and evaluate the stable character
obtained by invariantization and stable subtraction. `induced` sums these
values with the matrix coefficient $i_{M'}(\tilde G,G'(s))$.

Each `EllipticBlock` represents one elliptic inducing constituent and one
complementary Levi after regrouping the descent formula on p. 1194. Its
`scalar` is the coefficient of the constituent. Its `active` support is
contained in the upper support and stable under the subgroup $Z$. For
$s$ there, write $D_s,M,L_s$ for the three fixed centres in common
coordinates. With the split components supplied in the block, `eCoeff`
is the stable descent coefficient $d/[M\cap L_s:D_s]$. The quantity
$$
  X(s)=i_{M'}(\tilde G,G'(s))\,[M\cap L_s:D_s]^{-1}
$$
is assumed invariant under $Z$ as in II.1.14(9). The integral of `value`
over $Y$ uses the lower stable character on the constant term of the
transferred test at $s$. Use counting measure for the discrete height
fibre and the quotient measure for a real fibre.

`Transport` is the spectral use of (11). At each base translate one has
an auxiliary action and an elliptic trace. At each height the stable value
at the translated datum is evaluation on the corresponding transported
trace. The common functional $F$ on the dual of the cuspidal tests encodes
linearity in the elliptic character after identification of the transferred
tests. Only its values on the span of the transported traces matter.

Assuming transport, invariance of $X$, and integrability on the active
support, the second conclusion gives X.4.4(2) on p. 1195 and the vanishing
of each integrated weighted sum. The final hypothesis expresses the upper
stable value at each $s$ as the finite sum of these descent terms, using
elliptic reduction as in XI.2 and IV.2.8 cited there. The conclusion is
$I^{\tilde G,\mathcal E}_{M'}(\pi',\lambda,X,f)=0$. This formulation does
not construct the auxiliary data or establish elliptic reduction. The
single-group trace formula supplies the non-invariant characters before
the two recursions.

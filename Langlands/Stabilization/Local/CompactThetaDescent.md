# Constant terms of compact theta

The lemma in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.6, pp. 948–950, compares rows based at two Levi
spaces $M'\subseteq M$. `DescentGeometry.CompactThetaDescentStatement`
states the comparison and the equality of parabolic sections in (9).

## Indices and coefficients

Use $G,L$ for indices above $M$ and $K,H$ for indices above $M'$. The order
embedding `j` includes the former among the latter. The spaces `m`, `m'`
and `b H` are the twisted split components in a common Euclidean space. Use
`b (j G)` for the component of $G$. `roots G` is the finite root set for
choosing the parabolic of $G$ by its positive roots.

The coefficients in the two sums are

$$
 d(G,H)=d^G_{M'}(M,H),\qquad
 b(G,L,K,H)=d^G_K(L,H).
$$

The second is named `innerD`. Both use `Weighted.descentD`, with zero
extension outside the relevant Levi intervals. `ProductLaw` is the input
from weighted descent theory, MW II.1.7(5), used on p. 949. In summed form,
for $K\le H$ it gives
$\sum_L d(L,K)b(G,L,K,H)=d(G,H)$.

## Sections and maps

Choose the auxiliary vector $\xi_G$ orthogonal to `m` in `m'`. This represents
the class modulo $\mathcal A_M^G$ of the point used in VIII.1.6. `Q G H`
uses `GMFamily.descentSection` for its projection onto $\mathcal A_H^G$
along $\mathcal A_M^G$. `innerPoint G L K` first projects onto
$\mathcal A_K^L$ along $\mathcal A_M^L$, and `innerQ G L K H` uses this
point for the second section along $\mathcal A_L^G$. The two sections agree
whenever $d(L,K)b(G,L,K,H)\ne0$. The assertion compares positive root sets.
The application to parabolics uses generic vectors, as required for the two
input descent laws.

`p` takes the constant term from $M$ to $M'$ on almost compact orbital
classes. `ct G H` takes the constant term from $G$ to $H$ on compact orbital
classes. `test G H Q` takes the test function attached to the indicated
parabolic. Write $\theta$ and $\eta$ for the two solutions of VIII.1.5(1).
The conclusion is

$$
 p(\theta_G(x))=\sum_H d(G,H)\,\eta_H(\mathrm{ct}_{GH}(x)).
$$

The input hypotheses in addition to `ProductLaw` and the two recursions are
the ordinary weighted character descent formula from local trace formula
theory, and VIII.1.4(1) on the compact maps for the indicated sections
(`CompactDescent`). The statement leaves their realization on groups to
these theories. No identity between the two sections is assumed.

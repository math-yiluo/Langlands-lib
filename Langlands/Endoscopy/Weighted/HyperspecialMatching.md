# Rational matching classes on the hyperspecial coset

`Unramified.HyperspecialMatchingStatement` combines the parametrization
on p. 152 of Waldspurger, *A propos du lemme fondamental pondéré tordu*,
§5.4, with the support and multiplicity arguments preceding (2) on
p. 153. It concerns a regular row `r` of `InducedRegular` over a
characteristic-zero nonarchimedean local field. In this declaration \(G\)
denotes the Levi of the paper, with reductive model \(M\) and
`WaldspurgerGroupBound F G`. `RationalLevi` identifies its rational
group and twisted coset inside the ambient group and twisted space. The
model's integral subgroup is the inverse image of the hyperspecial subgroup.

Write \(j\) for the inclusion of rational in geometric points, \(\eta\)
for `T.base`, \(N\) for the geometric points of the connected fixed group,
and \(I=Z_G^\theta N\). Galois acts compatibly with both translations and
fixes the origin. The input `t` represents the rational left and \(I\)-right
double classes of \(y\) with \(\sigma(y)^{-1}y\in I\) for every \(\sigma\).
The exponential is injective on an adjoint-stable domain \(V\) and satisfies
the stated conjugation and Galois identities. The geometric vector
\(Z_0\in V\) has Galois-stable \(N\)-orbit and \(\exp Z_0\in N\).
Regularity is used in the forms
\[
 Z_G(\delta_0)\subset I,\qquad
 \operatorname{Stab}_N(Z_0)\text{ has roots of every positive degree},
 \qquad \delta_0=\exp(Z_0)\eta .
\]
The row is presented as the image of the rational points of the geometric
class of \(\delta_0\). Each original representative is given by a rational
point whose geometric centralizer has a divisible finite-index subgroup
giving the specified connected subgroup on rational points. This formulation
uses the geometric class and its torus parts as inputs. Identifying them
from endoscopic diagrams is a separate geometric question.

`AmbientUnitPosition` gives the realization, power, Iwasawa and projection
conditions for the ambient unit. The realization of each \(y\eta y^{-1}\)
has order prime to the residue characteristic. Rational elements of
\(\exp V\) become topologically unipotent in the ambient group.

`RepresentsTwistedLieClasses` chooses one vector per rational orbit in
the Galois-fixed part of \(y(N\cdot Z_0)\), under the rational points of
\(yNy^{-1}\), for \(y=t(i)\). The statement asserts existence and works
with every such choice, including empty sets. The geometric family
\(\phi(i,Z)=\exp(Z)y\eta y^{-1}\) satisfies `DescentFamily`. Its ambient
image lies in the row and meets every rational Levi class there.
An ambient conjugate can meet the unit only when the twist survives,
meaning that a rational Levi conjugate of \(y\eta y^{-1}\) meets `T.unit`.

There are finitely many surviving indices. If \(\eta\) is integral there
is at least one. If there are none the whole row misses the ambient unit
under all conjugations. Otherwise let \(h\) be their number. For every
enumeration by `Fin h`, the statement gives `SurvivingClasses` on the
corresponding finite fibres of the pair set, with the indicated images
of \(I\) and \(N\) after conjugation and restriction to rational points.
It records the conjugating elements, the original labels and the
transported connected centralizers. For every attained label \(k\) its
multiplicity \(d_k\) satisfies
\[
 d_k m_k=h,\qquad d_k=h/m_k,\qquad
 m_k=[Z_G(\delta_k)(F):G_{\delta_k}(F)] .
\]
The index in Lean uses the ambient twisted centralizer and the original
connected subgroup in the regular row, with `SurvivingClasses.connected`
identifying that subgroup after transport. Unattained labels miss the unit
by `SurvivingClasses.misses`.

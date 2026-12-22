# The character sums for recollement

`RecollementSumStatement` isolates the passage from the local character
formulas to cancellation in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VI.6.10, pp. 726–728 and 741–744.
The sum in (16) is over the global group of translations. The sum on the
right of (28) is over the associated local families. In the second case
of the proof, the statement gives (28) on a stable neighborhood of
$\epsilon$ by showing that both sums vanish there.

## Compatible representatives

Fix a finite set $V$ and a `ComponentDiagram` $c$. Assume that `c.assemble`
is surjective, the conclusion of the lifting step at (27) or its analogue
after (29). A `CentreAssociation` $d$ uses commutative groups. Global
representatives in $W$ have labels in $B$, and local representatives in
$P_v$ have parameters in $Q_v$. The two sides of the local factorization
are compared in $C_v$, which models the quotient by allowed local Levi
factors. The subgroup `pairs` is
$$
 S=\{(w,p)\in W\times\prod_v P_v :
 \mathrm{compare}(w)_v=\mathrm{twist}_v(p_v)\text{ for all }v\}.
$$
Here `translation` sends a pair to the label of $w$ and `family` to the
parameters of $p$. Write $\mathcal Z$ for the image of `translation`,
assumed finite, and $J$ for the image of `family`. Thus $\mathcal Z$ counts
labels admitting at least one simultaneous factorization, once apiece.

The comparison of `lift` of a connected global element is the reduction
of its localization, and reduction kills the connected local Levi factors.
A family $q$ is `Adjustable` if, at each $v$, some representative of $q_v$
has twist equal to the reduction of an element of the connected local
fixed centre $H_v^0$. This condition involves separate local choices.

## The two cases

* Under (25), the model for $\mathcal Z$ is (26). The local parameter is
  the class $x_v$ of p. 741. One can encode the local choices by the pair
  of a lift of $x_v$ and $\rho_{v,\mathrm{sc}}$, with twist the class of
  $x_v(1-\widehat\theta)(\rho_{v,\mathrm{sc}})$ modulo the connected
  Galois-fixed Levi centre. The decomposition on p. 742 supplies the
  adjustment in this notation. Given a character $\chi$ on $\prod_v Q_v$
  and $f$ on $\mathcal Z$ satisfying
  $f(\mathrm{translation}(s))=\chi(\mathrm{family}(s))$ for all $s\in S$,
  one adjustable family outside $\ker\chi$ suffices for $\sum_z f(z)=0$.
  This applies to the constant values of the functions of recollement
  with $\chi=\chi_G$.
* In the other case $P_v$ models $Z(\widehat R_v)^*$, $Q_v$ the local
  quotient of (29), and the comparison is modulo
  $Z(\widehat L_v)^{\Gamma_{F_v}}$, with twist induced by
  $1-\widehat\theta$. The change of representative on p. 744 motivates
  assuming every family adjustable. Then $J=\prod_v Q_v$. For the sum
  assume this product finite, and take finite commutative norm quotients
  $E_v$ with surjective maps $Q_v\to\operatorname{Hom}(E_v,\mathbb C^\times)$,
  written $q_v\mapsto\chi_{q_v}$.

In the second case let $X$ be a topological space with a relation `stable`.
The norm class map $N:X\to\prod_v E_v$ is constant on related points and
locally constant at $\epsilon$, with $N(\epsilon)_v\ne 1$ for some $v$.
It models the image of the endoscopic norm relative to the original
twisted norm image. Assume the character formula for every compatible
pair and every $x$,
$$
 f_{\mathrm{translation}(s)}(x)=
 \prod_v\chi_{\mathrm{family}(s)_v}(N(x)_v).
$$
The product is `normCharacter` evaluated at `family` of $s$. On a
neighborhood of $\epsilon$ closed under the stable relation one has
$$
 \sum_{z\in\mathcal Z} f_z(x)=\sum_{q\in\prod_v Q_v}
 \prod_v\chi_{q_v}(N(x)_v)=0.
$$
No bijection of the two indexing groups is required. The statement
leaves the local transfer calculations, the geometric interpretation of
nonrelevance and the construction of the norm classes as inputs.

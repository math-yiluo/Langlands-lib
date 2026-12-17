# The four cases for the cocharacter multiplier

`Langlands.Endoscopy.Weighted.DiagramRootScaleStatement` computes the
integral multipliers and compares the Cartan pairings in the diagram
of Waldspurger, *À propos du lemme fondamental pondéré tordu*
(`waldspurger-2009-twisted-weighted-fl`), §§5.3 and 6.3 pp. 151 and 170.
It uses the root tables in *L'endoscopie tordue n'est pas si tordue,
intégrales orbitales* (`waldspurger-endoscopie-tordue-2006-manuscript`),
§3.3 pp. 27–28, applied as in §3.6 pp. 33–34.

`DiagramTorusMaps D D' E A B` records the following cocharacter maps.
The intended groups in the five positions are $G$, $M'_\epsilon$,
$\bar G_{\rm SC}$, $M'_{\epsilon,\rm SC}$ and $\bar H_{\rm SC}$.
The maximal torus for the second position is identified with the
first endoscopic torus using the diagram.

* $\pi:D.Y\to D'.Y$ is the [quotient map](DiagramTorus.md) for the
  twist $s$ of period $n$.
* $f:E.Y\to D.Y$ embeds into the $s$-fixed lattice.
* $e_1:A.Y\to D'.Y$ and $e_2:B.Y\to E.Y$ are injections. The second
  incorporates transport from the torus of $\bar H$ to the inverse
  image of the Levi torus in the ambient simply connected group.

`DiagramRootTable` assumes a bijection of root indices taking the
simple set onto the simple set. In each matched pair choose an
ambient root $\alpha$ of $D$ and a length $d>0$ dividing $n$.
Write $N_d$ for a sum of $d$ successive translates starting with the
identity. In evaluating a root sum at $x$ we sum
$\alpha(s^\ell x)$ for $0\le\ell<d$. This gives the orbit sum for
the intended choice of $d$. Write $a,b$ for the roots on sides
$A,B$ in that order. The four parameters of a row are the case and
the three factors $u,v,m$ below, given by `firstCorootFactor`,
`secondRootFactor` and `normFactor`.

| Case in §3.3 | $u$ | $v$ | $m$ |
| --- | ---: | ---: | ---: |
| Type 1 | 1 | 1 | 1 |
| Type 2, $N(\alpha)(\nu)=1$ | 1 | 1 | 2 |
| Type 2, $N(\alpha)(\nu)=-1$ | 1 | 2 | 1 |
| Type 3 on the first side | 2 | 1 | 1 |

In the last row use the type 2 summand $\alpha$ of the type 3 root
$\alpha+s^{d/2}\alpha$ in the manuscript's notation for the root
action. In both cases involving passage between types 2 and 3 the
two summands have equal restriction to the fixed torus, and summing
the paired roots over half the orbit gives the full sum of the
summands. This accounts for the factors of two. The last three rows
require $d$ even.

The Lean hypotheses on coroots are

$$
 e_1(a^\vee)=u\,\pi(\alpha^\vee),\qquad
 f e_2(b^\vee)=u m\,N_d(\alpha^\vee).
$$

Those on roots are

$$
 a(y)=v m\,(N_d\alpha)(x)\quad\text{if }\pi(x)=e_1(y),\qquad
 b(z)=v\,\alpha(f e_2(z)).
$$

For each row $i$ the statement asserts that $k_i=m_i d_i$ is positive
and coprime to every natural number coprime to $n$, and that

$$
 \pi f e_2(b_i^\vee)=k_i e_1(a_i^\vee),\qquad
 k_j\langle a_i,a_j^\vee\rangle=k_i\langle b_i,b_j^\vee\rangle .
$$

Indeed, projection identifies all translates of a coroot, and a
root sum on a fixed cocharacter evaluates to the length times one
evaluation. Doubling the multiplier in the second row introduces
no additional prime divisor since $d$ is even. The scale in the
inverse direction is $1/k_i$. The arithmetic assertion is conditional
on coprimality with the period. Identifying the tables for actual
centralizers, including the based bijection and the Galois action,
is separate from this calculation.

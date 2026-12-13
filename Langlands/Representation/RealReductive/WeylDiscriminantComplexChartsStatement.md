# Complex polynomial charts for the Weyl discriminant

Fix a real reductive group $R$ of inner type and Iwasawa coordinates $d$.
`RealReductiveGroup.HasWeylDiscriminantComplexCharts` uses two finite
dimensional real normed spaces $E,F$, a polynomial map $p:E\to F$ (tested
by linear functionals), and a map $\pi:E\to {}^0G$. Fix a basis of the Lie
algebra of the norm-one group of size $m$. Write $\varphi_x(t)$ for the
product of exponentials in this basis, left translated by $x$. There are
finitely many pairs of real linear maps
$$
 U_i:F\to F,\qquad q_i:F\to\mathbb C^m.
$$
The first map selects equations and the second selects complex coordinates.

For every natural number $n$ and regular $x\in {}^0G$ of Cartan length less
than $n+1$, one can choose an index $i$, a map $u:\mathbb R^m\to E$ of class
$C^1$ at zero, and positive scales $s_j$. The following properties hold.

* Near zero, $\pi u=\varphi_x$ and $U_i p u=0$.
* At the base point, $\ker(U_i\,dp_{u(0)})\subseteq\operatorname{im}(du_0)$.
* Each coordinate satisfies $|(q_i p u(0))_j|\le s_j$ and
  $|\log s_j|\le B(n+1)$ for a fixed natural number $B$.
* Let $M$ have columns $q_i\,dp_{u(0)}\,du_0(e_j)$ for the real standard
  basis vectors. For fixed $C>0$ and $b\ge 0$ the determinant satisfies
  $$
  \Xi_d(x)\prod_j s_j < C(n+1)^b |\det_{\mathbb C} M|\sqrt{|D_R(x)|}.
  $$

`WeylDiscriminantComplexChartsStatement` asserts that these hypotheses
imply `RealReductiveGroup.HasWeylDiscriminantCharts` for every Haar measure
on the norm-one group with its Borel measurable structure. This criterion
is motivated by polynomial fibre counting. The tangent condition permits
one to check injectivity of the projected differential on the lift, while
rounding the logarithms permits a polynomial number of real projections.

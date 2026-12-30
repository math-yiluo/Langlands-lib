# Regular principal comparison from a family of group indices

`PrincipalRayStatement` recovers regular coefficients of matching tests
from the two group orbital sums. It uses the square dilations in
[RegularRayStatement](../Tempered/RegularRayStatement.md). The change
of scale is [RayShiftStatement](RayShift.md).

## Assumptions

Let $T$ be twisted transfer data for a group $G$ and indices $I$, and let
$SO_i$ be distributions on a group $L$. Take two finite-dimensional spaces
$X,Y$ over a nonarchimedean local field $F$, with commuting scalar and
continuous group actions by $H,L$, respectively. The acting groups are
locally compact, $\sigma$-compact and nonarchimedean. Assume character germs
$D,E$ with finite sets of regular labels, invariant fibers and regular
degrees $d_X,d_Y$ of the same codimension $r$ in their respective spaces.
Let $s\in F^\times$ satisfy $s^{2n}\to0$ and $|s|_F<1$ for the Haar modulus.
Take measured orbital rows $A,B$ satisfying `RegularSlices` at $s$ with
weights $\Delta$ and $1$ for these germs.

Write $R_X(u),R_Y(u)$ for regular dilations in the respective degrees,
$q(u)=|u|_F^{-2r}$, and let $U,V$ carry tests on $X,Y$ to tests on $G,L$.
Fix $c\in\mathbb C$, $d\in\mathbb R$ and a sequence $t_l\in F^\times$.
For every sufficiently large $n$, assume there is a sequence of indices
$\alpha_l\in I$ such that, with $u=t_ls^n$,

* the twisted transfer sum at $\alpha_l$ on $U(R_X(u)x)$ is
  $cd\,q(u) A(x)$ eventually in $l$ for each $x$,
* $SO_{\alpha_l}(V(R_Y(u)y))=q(u) B(y)$ eventually in $l$ for each $y$.

In a contracting application, the first identity has the form of
[the signed row formula](SignedRayRows.md) at each fixed $n$. Both rows
must be independent of $n$. The thresholds in $l$ can depend on $n$ and
the test. No rate of contraction for $t_l$ is required by this implication.

## Conclusions

Say that $x,y$ match if eventually in $l$ the group tests $U(R_X(t_l)x)$
and $V(R_Y(t_l)y)$ match at every index for $T,SO$. For each matching pair,

$$
 B.\mathrm{ray}(d_Y,s,n)(y)=cd\,A.\mathrm{ray}(d_X,s,n)(x)
 \quad\text{eventually in }n,\qquad
 \sum_j E_j(y)=cd\sum_i\Delta_i D_i(x),
$$

where $D_i,E_j$ are the regular orbital distributions. Given linear
operators $R,S$ on tests, assume that for every $x$ there exists a $y$
with both $x,y$ and $\gamma R x,Sy$ matching. If $d>0$ and
$c,\gamma,\Delta_i$ have modulus one, the two charts with the indicated
group tests and regular distributions $D_i\circ R,E_j\circ S$ satisfy
[RegularChart.Transfers](PrincipalRegular.md) with positive factor $d$,
phase $c\gamma$ and weights $\Delta$. The existence of such matches,
in particular when the operators are Fourier transforms, remains an input.

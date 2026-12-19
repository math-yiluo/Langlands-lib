# Unique test sections and the Whittaker value for the unitary group in three variables

`Langlands.Endoscopy.SU21.testSection` proves
[`TestSectionStatement F E`](TestSection.md) for a quadratic extension $E/F$
of characteristic-zero nonarchimedean local fields, in independent universes
`u` and `v`. The statement comes from the proof of Proposition 2.7.4 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed
pp. 60–62 (registered as `agikms-2410-13504-v3-pdf`). As there, the section is
defined on the open cell by solving for the unipotent coordinates in the last
row and extended by zero on the Borel subgroup. Local constancy at the
boundary uses the compact support of the tensor. Uniqueness uses the fact that
elements of the open cell come arbitrarily close to the identity.

## Notation

The group `group F E` consists of the $g\in\mathrm{GL}_3(E)$ with
$\det g=1$ and $\bar g^{\mathsf T}Jg=J$, where
$J=\begin{psmallmatrix}0&0&1\\0&-1&0\\1&0&0\end{psmallmatrix}$ and the bar
$\sigma$ is the nontrivial automorphism of $E/F$
([Coordinates](Coordinates.md)). The representative is $\tilde w=J$, so
$\tilde w^{-1}=\tilde w$. The torus is $m(a)=\mathrm{diag}(a,\bar a/a,\bar a^{-1})$,
and
$$
 n(b,c)=\begin{pmatrix}1&b&p(b,c)\\0&1&\bar b\\0&0&1\end{pmatrix},\qquad
 p(b,c)=\tfrac12 b\bar b+c,
$$
for $b\in E$ and $c$ in the trace-zero line $E_0$. The function `skewPart`
sends $z$ to $(z-\bar z)/2$, and `skewPart (pivot b c) = c`. Write
$(r_1,r_2,r_3)$ for the last row of $g$.

## Algebraic decompositions

Since $J^2=1$, the matrix $J\bar g^{\mathsf T}J$ is a left inverse of $g$, hence
also a right inverse, so $gJ\bar g^{\mathsf T}=J$. Its entry $(2,2)$ is the
row identity
$$
 r_1\bar r_3+r_3\bar r_1=r_2\bar r_2 .
$$
Entries $(0,0)$ and $(0,2)$ of $\bar g^{\mathsf T}Jg=J$ give two column identities.

*Borel subgroup.* If $r_1=r_2=0$, the first column identity gives
$g_{10}\bar g_{10}=0$, so $g_{10}=0$. The second gives
$\bar g_{00}g_{22}=1$, and $\det g=g_{00}g_{11}g_{22}=1$. Hence
$m(g_{00})^{-1}g$ is upper unipotent, and `upper_iff` writes it as some
$n(b,c)$. So $g=m(a)n(b,c)$ (`upper_decomp`).

*Open cell.* Let $r_1\ne0$, $\beta=r_2/r_1$, $z=r_3/r_1$ and
$\gamma=\mathrm{skewPart}(z)$. The row identity divided by $r_1\bar r_1$ reads
$z+\bar z=\beta\bar\beta$. Therefore $p(\beta,\gamma)=z$ (`row_pivot`), that
is, the last row of $g$ equals $r_1(1,\beta,p(\beta,\gamma))$.
The last row of $g\,n(b,c)\,\tilde w$ is
$(r_1p(b,c)+r_2\bar b+r_3,\,-(r_1b+r_2),\,r_1)$. For $(b,c)=(-\beta,-\gamma)$ the
first two entries vanish, again by $z+\bar z=\beta\bar\beta$. The Borel case
and $n(-\beta,-\gamma)=n(\beta,\gamma)^{-1}$ then give
$$
 g=m(a)\,n(b',c')\,\tilde w^{-1}n(\beta,\gamma)
$$
for some $a,b',c'$ (`bigcell_decomp`).

Finally, the last row of $m(a)n(b,c)g$ is $\bar a^{-1}$ times that of $g$
(`last_row`), and the last row of $\tilde w^{-1}n(b,c)$ is $(1,b,p(b,c))$
(`cell_row`).

## The section

The induced space is defined in [Induced](Induced.md). Its transformation law
is $f(m(a)n(b,c)g)=\omega(a)f(g)$ with
$\omega(a)=\chi(a)\mu(\bar a/a)|a|_E^{s+1}$. In Lean, `weight` is this
character as a homomorphism $E^\times\to\mathbf C^\times$, the product of the
inducing character and a complex power of the residue-normalized absolute
value (`weight_apply`). It is locally constant (`weight_locallyConstant`).
Here $E^\times$ is a totally disconnected locally compact group, so a continuous
character into $\mathbf C^\times$ is locally constant, and so is the
absolute value.

Put $\lambda(0)=0$ and $\lambda(y)=\omega(\bar y^{-1})$ for $y\ne0$. Then
$\lambda(\bar a^{-1}y)=\omega(a)\lambda(y)$ and $\lambda(1)=1$. The section is
$$
 f_0(g)=\lambda(r_1)\,\varphi(r_2/r_1)\,h\bigl(\mathrm{skewPart}(r_3/r_1)\bigr)
$$
(`sec`). It vanishes when $r_1=0$.

* *Transformation law* (`sec_law`). Left multiplication by $m(a)n(b,c)$ scales the
  last row by $\bar a^{-1}$. This leaves the ratios unchanged and multiplies
  $\lambda(r_1)$ by $\omega(a)$.
* *Values on the cell* (`sec_cell`). At $\tilde w^{-1}n(b,c)$ the last row is
  $(1,b,p(b,c))$, so the value is $\varphi(b)h(c)$.
* *Local constancy at $g_0$ with $r_1(g_0)\ne0$* (`sec_eventually_open`).
  The matrix entries are continuous on the group, and so is conjugation (it is
  $F$-linear). Units form an open subset of $E$ carrying the subspace topology,
  so $\lambda$ is locally constant near $r_1(g_0)$, and $\varphi$ and $h$ are
  locally constant. Hence all three factors are constant near $g_0$.
* *Local constancy at $g_0$ with $r_1(g_0)=0$.* Here $f_0(g_0)=0$. The set
  $C=\{(b,p(b,c)) : b\in\operatorname{tsupp}\varphi,\ c\in\operatorname{tsupp}h\}$
  is compact. If $f_0(g)\ne0$ then $r_1\ne0$ and, by `row_pivot`,
  $(r_2,r_3)=r_1(b,p(b,c))$ with $b=r_2/r_1$ and $c=\mathrm{skewPart}(r_3/r_1)$
  in the supports (`sec_ne_zero`). The set $T$ of $g$ with
  $(r_2,r_3)=r_1(z_1,z_2)$ for some $z\in C$ is the projection of a closed
  subset of $G\times C$. It is closed because $C$ is compact
  (`isClosedMap_fst_of_compactSpace`). The point $g_0$ is not in $T$: otherwise its
  last row would vanish, contradicting $\det g_0=1$. So $f_0$ vanishes on the
  open neighbourhood $G\setminus T$ of $g_0$.

Together these give `sec_mem`, and $f_0$ satisfies `IsTestSection`.

## Uniqueness

Let $d$ be the difference of two test sections for the same data. It lies in
the induced space, and $d(\tilde w^{-1}n(b,c))=0$ for all $b,c$
(`eq_zero_of_cell`, `section_unique`).

* On the open cell, the decomposition above and the transformation law give
  $d(g)=\omega(a)\,d(\tilde w^{-1}n(\beta,\gamma))=0$.
* Next, $d(1)=0$. The map $x\mapsto \tilde w\,n(x,0)\,\tilde w$ is continuous
  (`continuous_n`, using $n(x,0)^{-1}=n(-x,0)$ for the topology on units) and
  sends $0$ to $1$. Its lower left entry is $p(x,0)=x\bar x/2$, which is nonzero for
  $x\ne0$ (`pivot_ne_zero`). Since $d$ is locally constant and the local field
  $E$ has nonzero elements in every neighbourhood of $0$
  (`LocalField.exists_nonzero_mem_of_mem_nhds_zero`), $d(1)$ equals a value of
  $d$ on the open cell, which is $0$.
* If $r_1=0$, the row identity gives $r_2\bar r_2=0$, so $r_2=0$. By the Borel
  case $g=m(a)n(b,c)$, and $d(g)=\omega(a)d(1)=0$.

## The Whittaker integral

For a test section $f$ (`whittaker_eq`) the integrand of the
[Whittaker integral](Induced.md) is $\varphi(b)h(c)\psi_E(-b)$. Pulling the
constants out of the inner and outer integrals (`integral_const_mul`,
`integral_mul_const`, which need no integrability hypotheses) gives
$$
 \Omega(f)=\Bigl(\int_E\psi_E(-b)\varphi(b)\,db\Bigr)\Bigl(\int_{E_0}h(c)\,dc\Bigr)
 =\widehat\varphi(-1)\,\widehat h(0),
$$
because $\beta(t,0)=0$ in the kernel of the [line transform](TraceMeasure.md).

## The tests

Let $\varphi$ be `TateRecovery.unitTest` for $\psi_E$ and $dx$
([TateRecoveryExample](../TateRecoveryExample.md)). Its Fourier transform is the
indicator function of the units $\{|x|_E=1\}$, so it is supported away from
$0$, and $\widehat\varphi(-1)=1$. Let $h$ be the characteristic function of
$V=\{t\in E_0 : |t|_E\le1\}$. This set is clopen, as the preimage of the closed
unit ball of $E$, and compact, since $E_0=\{x : x+\bar x=0\}$ is closed in $E$
and the closed unit ball of $E$ is compact. Then
$\widehat h(0)=dy(V)$. This is positive because $V$ is open and contains $0$,
and finite because $V$ is compact. So $\widehat\varphi(-1)\widehat h(0)=dy(V)\ne0$
(`tests_exist`).

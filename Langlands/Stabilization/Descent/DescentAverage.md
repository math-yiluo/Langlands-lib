# Averaging the transfer sum

`Langlands.Stabilization.Descent.DescentAverageStatement` describes a single
local class in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.2 (p. 873), VII.7.16 and the two cancellations in
VII.8.1 (pp. 915–916). It also includes the character sum in VII.6.9
(pp. 857 and 862).

## The two finite sets

`J` indexes $J(H)$ and `D` indexes the representatives in $\dot D_F[d_V]$.
Write $\Delta=\sum_{j\in J}\delta_j[d_V]$. For every $j\in J$ the first
hypothesis identifies $J$ with the translate of $P_0$ through $j$ and gives

$$\delta_{e(p)}[d_V]/\delta_j[d_V]=\chi(p)^{-1}.$$

Here $\chi$ is evaluation of the pairing with $(V_S,t)$ on $P_0$. The second
hypothesis supplies the geometric implication of VII.6.9 that for nonempty
$J$, triviality of this character implies a rational representative. The first
conclusion is $\Delta=0$ if $D$ is empty. Neither $J$ nor $D$ is assumed
nonempty.

## Large auxiliary sets

`W` ranges over finite subsets of the set `ι` of places, ordered by inclusion.
`∀ᶠ W in atTop` means for all `W` containing some fixed finite set. Thus the
choices for small sets are immaterial. For each $d$ write

$$m_d(W)=\frac1{|U[W,d]|}\sum_{u\in U[W,d]}
 \omega(s(W,d,u)h[W,d])\bar f[d,u].$$

`G` is the group in which the representatives `s` and the auxiliary elements
`h` are multiplied, with character `ω`. The local quotient indices are finite
and nonempty. `f` and `g W d u` stand for $\bar f[d_V]$ and $\bar f[d,u]$ in
a complex module. The average `descentAverage (a W)` of VII.7.1(3) is the
sum of the $m_d(W)$.

We take the vanishing of that sum for empty $J$ as an eventual input
(VII.7.1). For each replacement of the local representative and transfer
factor we assume invariance of $\Delta\bar f[d_V]$ under the replacement
and the comparison $\delta'_j=\omega(s(W,d,u)h[W,d])$ of VII.6.10. These are
the two steps used on p. 873 before averaging.

## The weights

Write $R=|P_0|/|D|$ for nonempty $D$. For each $d$ we assume the value of $R$
from VII.7.10 and the formula for $c=c[d_V]$ of VII.5.9 used on p. 916,

$$R=C^{-1}\tau_d r_d^{-1}l_d v_d^{-1},\qquad c=l_d^{-1}.$$

Here $C=C(\tilde G)$, $\tau_d$ is the connected Tamagawa number, $r_d$ and
$l_d$ are the rational and local stabilizer indices, and $v_d$ is the
connected lattice covolume. The formulas impose no conditions if $D$ is
empty. The conclusion for large $W$ gives $\Delta f=R\sum_d m_d(W)$ when
$D$ is nonempty, and in all cases

$$\Delta f=C^{-1}\sum_d \tau_d r_d^{-1}l_d v_d^{-1}m_d(W),\qquad
 Cc\Delta f=\sum_d\tau_d r_d^{-1}v_d^{-1}m_d(W).$$

The statement concerns the weighted vectors prior to applying the stable
unipotent distribution. It does not assert the transfer, geometric or volume
inputs, or perform the later reindexing in VII.8.

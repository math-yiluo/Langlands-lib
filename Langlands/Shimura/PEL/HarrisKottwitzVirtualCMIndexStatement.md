# The CM period frame and the valuation of its averaged form

`VirtualCMModel.GeometricPeriodIndexStatement` strengthens the conclusion of
`VirtualCMModel.exists_geometricPeriod` by retaining an identity of determinant
orders for the **same** regular period frame $f$ and complex Riemann form $\Omega$.
The comparison away from $p$ uses the normalized form before averaging.

`VirtualCMModel.PeriodIndex` uses a CM trace basis $H$ and a finite
Dieudonné realization with coherent duality. Write $W=W(k)$ and
$F=\operatorname{Frac}(W)$. For any rational basis $b$ of the CM field, any
integral Witt basis $v$ of the contravariant module of the geometric fibre,
and any integral period basis $w$ with the same finite index type, form

* $G$, the Gram matrix on $b$ of `InitialPolarization.averageForm` applied to
  the negative rational period form in the coordinates $f$,
* $O_{ij}=v_i^*(\mathrm{op}(v_j^*))$, using the dual of the extension of $v$
  to $F$. Here $\mathrm{op}$ is `VirtualDatum.frameOperator` for the averaged
  geometric polarization with `weilTowerIso` and `FiniteSource.withDual`,
* $D$, whose column $j$ gives the coordinates of $f(b_j)$ in $w$ extended
  to the rationals.

The predicate requires both $\det G$ and $\det O$ to be nonzero and asserts
$$
  v_p(\det G)=v_p(\det O)+2v_p(\det D),
$$
using `wittOrder` after mapping rational determinants to $F$.
This is the comparison suggested by computing the degree of one integral
multiple of the polarization on the two fibres. A common scalar on the
forms contributes the same determinant power on both sides. In period
coordinates the Gram matrix changes by $D^{\mathsf T}(-)D$, giving the
factor two. The statement keeps this term for arbitrary rational bases.

The auxiliary theorem `periodFrame_integral` proves stability of the
period lattice under the full ring of integers in these coordinates. It
uses the equivariance of $f$, `complexAction_integral` and the fact that
the rational period action of an actual endomorphism is the scalar extension
of its integral period map.

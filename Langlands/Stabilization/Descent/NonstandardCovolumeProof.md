# Integral and real determinants in nonstandard Levi descent

`nonstandardCovolume` proves [`NonstandardCovolumeStatement`](NonstandardCovolume.md).
The formulas compared are those of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
VII.9.4, pp. 926–927, and VII.9.5 (1)–(2), pp. 929–930, with the
covolume convention of VII.4.1 (3), p. 796.

Write $u$ for an omitted orbit, $b_u>0$ for its scale and $m_u=nb_u$
for its integral power. The proof computes two determinants in the bases
of the statement.

* For the index use $f=nj$ as a $\mathbb Z$-linear map. It is injective
  since $n>0$ and $j$ is an equivalence. `index_of_diagonal` carries the
  first lattice basis along $f$ to a basis of its image. Each new vector
  is $m_u$ times the respective second basis vector, giving inclusion
  by expansion in the new basis. `AddSubgroup.relIndex_eq_natAbs_det`
  computes the index as the absolute value of the integral determinant.
  Multilinearity gives $\prod_u m_u$, the order of $\ker\widehat j_n$
  by `DualCenterData.kernel`.
* For the covolume, `covolume_of_diagonal` takes the real basis associated
  to the second lattice and pulls it back by $j^{-1}$. Its fundamental
  domain is the preimage of the second fundamental domain, so its measure
  is the second covolume by measure preservation. In the pulled-back basis
  the first lattice basis has determinant $\prod_u b_u>0$.
  `ZLattice.covolume_eq_det_mul_measureReal` then gives
  $\operatorname{covol}_\mu(\Lambda_1)=(\prod_u b_u)\operatorname{covol}_\nu(\Lambda_2)$.
  The second covolume is nonzero. Division and `DualCenterData.coefficient`
  identify the quotient with $n^{-|S|}|\ker\widehat j_n|$, where $S$ is
  the omitted orbit set.

These are the lattice identities for corresponding Haar measures. The
proof uses no choice of unit covolume and makes no assertion about
the values of the separate Tamagawa numbers.

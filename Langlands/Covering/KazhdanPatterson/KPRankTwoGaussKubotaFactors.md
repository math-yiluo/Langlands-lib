# Weyl conjugation at a rank-two Kubota level

The rank-two Whittaker calculation in Kazhdan and Patterson's *Metaplectic forms*,
§II.3, uses a section supported on the product of the inducing Borel subgroup,
a lifted principal congruence subgroup and the reversing Weyl lift. The
normalization of the lifted level by this Weyl lift lets the section be right
invariant under the level.

`rankTwoPrincipalFactors` factors a principal congruence matrix into a lower
transvection, a diagonal matrix and an upper transvection. Dividing the two
off-diagonal entries by the leading principal unit gives the root coordinates.
The second diagonal entry is the Schur complement. Both root coordinates and
both diagonal increments lie in the level ideal.

`kubota_conj_weyl_mem` lifts this factorization by the two root formulas and the
diagonal formula of `IsKPRankTwoKubotaLevel`. The latter applies when the diagonal
principal units have \(n\)-th roots in the local field. Injectivity of projection
on the image of the splitting identifies the product of the lifted factors with
the original element. Weyl conjugation exchanges the two roots because the
square of the Weyl lift is central. It permutes the diagonal factors, whose
\(n\)-th powers commute in the torus preimage. The same central square makes
conjugation by the inverse agree with conjugation by the Weyl lift, giving
`kubota_conj_weyl_inv_mem`.

# Parabolic integration for a joint infinite test

This module applies the normalized orbital conventions of Arthur, *A stable trace formula I*, §1, pp. 17–19, to the archimedean block of the induction comparison in §10, pp. 139–140. It extends the local calculation of `UnipotentParabolicQuotients` to the joint test space `InfiniteData.Test`.

`jointConstant` evaluates the ambient test at the tuple of points $k_w^{-1}i_w(y_w)u_w k_w$, integrates over the product of radical and compact coordinates and multiplies by the product of half moduli. No decomposition of the test into products of functions is required.

`joint_classical` starts with a pair of regular tuples, common Iwasawa and centralizer data at each place, the local radical Jacobian laws, and the two families of convergent orbital integrals. It assumes continuity of the ambient test on the component tuple and the pointwise formula for the constant term there. `slices` pulls back the ambient integral by the product of the quotient maps and regroups the variables using `measurePreserving_piProdEquiv`. Fubini now separates the Levi cosets from the remaining coordinates. For each fixed tuple of Levi cosets, `fibres` makes the simultaneous radical substitution. The scaling of the product measure follows by evaluation on measurable rectangles. The change of variables multiplies the classical ambient integral by the product of the half moduli and absolute Jacobians to give the classical Levi integral.

`joint_normalized` inserts the two products of discriminant weights. With the corresponding local scalar identities its factor is the product of the local normalized factors. The proof leaves the geometric construction and normalization of the parabolic data as hypotheses.

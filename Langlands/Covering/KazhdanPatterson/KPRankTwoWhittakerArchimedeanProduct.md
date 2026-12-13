# The product of complex Jacquet integrals in rank two

The product expansion for the Whittaker coefficient in Kazhdan and Patterson,
*Metaplectic forms*, §II.2, includes an integral at every complex place. In
§II.3 the finite expression retains the weights of the rational diagonal at
these places. The comparison here uses a character with the standard complex
components and its rescaling by a rational unit $a$.

Evaluation at each place identifies the adelic projection of a complex splitting
with the insertion of the complex matrix. The same calculation for the lift of
a rational diagonal gives its complex diagonal, so the lift differs from the
split diagonal by a central coefficient. The inclusion of the additive
completion intertwines multiplication by $a$ with adelic multiplication by its
diagonal image.

`exists_kpRankTwoWhittakerArchimedeanProduct` uses the inverse local lift of
$\operatorname{diag}(a,1)$ as the right translate. At each place the local
change of variables in `kpRankTwoWhittakerLocalJacquetIntegral_inr_eq_mul_coordinate`
gives the coordinate integral, two weights and a Haar scaling constant.
`kpRankTwoWhittakerLocalWeight_inr_mul_rootAbs` identifies the left weight with
the factor of the finite expression. The remaining weight, including the
central contribution, times the Haar scaling constant is entire and nowhere
zero in the root parameter. Its product over all complex places is independent
of the rational diagonal indexing the sum.

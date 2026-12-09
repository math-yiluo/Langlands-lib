# The Weyl discriminant coefficients of small Cartan exponentials

`polynomialDivXPow p r` shifts the coefficients of `p` down by `r`. It commutes with coefficient maps. If the first `r` coefficients of `p` vanish, multiplying by `X ^ r` recovers `p`. This operation removes the zero factor from a characteristic polynomial whose trailing degree is `r`.

The Weyl discriminant coefficients of `g` are the coefficients of the characteristic polynomial of `Ad(g) − 1`. For an endomorphism with complementary range and kernel, induction on the power killing a vector in its generalized zero eigenspace shows that the vector lies in the kernel. Conversely, if the kernel is the generalized zero eigenspace, the kernel of the square equals the kernel, so the kernel and range are disjoint and complementary in finite dimension.

A Lie regular element `X` has an Engel subalgebra of minimal dimension, and the minimal Engel subalgebra argument proves it is Cartan. For small nonzero `t`, the fixed subalgebra of `exp(tX)` is this Engel subalgebra, and the adjoint range of `Ad(exp(tX)) − 1` is complementary to it. Its generalized zero eigenspace then has the same dimension as the Cartan subalgebra. The dimension equals the trailing degree of the characteristic polynomial, so the first nonzero coefficient at these exponentials has index equal to the Lie algebra rank.

The comparison relates Lie algebra regularity and the discriminant in the setting of Wallach, *Real Reductive Groups I* (1988), §2.3 and §2.4, printed pp. 56–63.

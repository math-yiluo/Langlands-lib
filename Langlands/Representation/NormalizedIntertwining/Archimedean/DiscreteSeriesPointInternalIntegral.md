# The convergent integral for an internal refinement permutation

`InternalRefinementSliceIntegralStatement` evaluates the integral of a
permutation acting within the coarse blocks of a refinement. If each inner
operator is given by its absolutely convergent intertwining integral and the
input slice belongs to the tensor span of the inner inductions, the fine
integral converges on that slice. Its value on the slice is the tensor of the
inner operators.

The fine Weyl representative and inversion radical lie in the coarse Levi.
The determinant modulus of each component of their product is one, so it leaves
the outer inducing character unchanged. The measure-preserving coordinate
bijection then reduces the integral of a pure tensor to a product of the inner
integrals. Linearity extends the identity and absolute convergence to the
whole tensor span. This is the convergent-integral step in inducing local
exchanges as in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.8,
printed pp. 637–638.

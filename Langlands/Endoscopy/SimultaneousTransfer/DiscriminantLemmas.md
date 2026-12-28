# Determinants and adjoint differentials for discriminant comparisons

`LeviDiscriminant.detModuloKernel_exact` gives the product formula for the
moving determinant in an equivariant short exact sequence. When the quotient
endomorphism is injective, dividing the first two spaces by the kernels of
their endomorphisms leaves an exact sequence. The determinant on the middle
quotient is the product of the determinant on the first quotient and the
ordinary determinant on the last space. See [moving determinants in twisted
parabolic descent](LeviDiscriminant.md).

`RegularSlice.continuous_adjoint` gives continuity of each scalar coordinate
of the twisted adjoint differential over a nonarchimedean local field. It
applies to a fixed vector and linear functional as the rational point varies.
In [the projected discriminant calculation](StableDiscriminant.md), this
continuity makes the determinant computed from fixed lifts continuous.

# Unweighted mass at the base Levi

For a measured height block $B$ let
\[
  m(B)=\sum_{c\in B.C}\int_{B.X(c)} f_c(t)\,d\nu_c(t).
\]
This is `HeightBlock.mass`. With s-finite class measures it is multiplicative for the product of two independent blocks, by the formula for the integral of a product of functions in separate variables and the finite double sum.

For `LeviBlock.value_bot` choose a face with Levi space the bottom flat $a$. Its weight is computed after projection to $a\cap a^\perp=0$. The family of chambers used in the weight is nonempty by `exists_parabolic_posSet_subset`. Hence the projected convex hull is the entire zero space. The parallelepiped of its standard orthonormal basis is this same set, so its Euclidean volume is one. This proves `projectedWeight_bot` and `leviFaceWeight_self`. Descent to this face gives $B(\bot)=m(B.\mathrm{block})$. In particular `LeviBlock.product_bot` identifies the bottom value of a product with the product of the bottom values.

The same face computation and admissibility give integrability of each density. `HeightBlock.PositiveMassSupport` requires the real parts of the densities to be nonnegative almost everywhere and the support of at least one real part to have positive measure. Passing the real part through the finite sum and each integral, the integrals are then nonnegative and at least one is positive. This proves `HeightBlock.mass_re_pos` for integrable densities and `LeviBlock.value_bot_ne_zero` under the support condition. These are sufficient conditions for nonvanishing of a block in the splitting formula.

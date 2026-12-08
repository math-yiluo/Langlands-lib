# Archimedean Haar scaling on rectangular blocks

For `u ∈ GL_a(F)` and `v ∈ GL_b(F)`, the pushforward of additive Haar
measure on the rectangular matrix space by \(X \mapsto u^{-1}Xv\) is the
original measure scaled by \(|\det u|_F^b / |\det v|_F^a\).
`map_rectangular_inverse_mul_addHaar` gives this formula for real and complex
coefficient fields, with the complex absolute value normalized as
\(|z|_{\mathbb C} = \|z\|^2\).

The proof applies Mathlib's real linear Haar change of variables to the
two-sided multiplication equivalence. The rectangular determinant formula
reduces its real determinant to the field norms of the two square
determinants, raised to the respective column and row counts. In the real
case the field norm is the identity. In the complex case it is the squared
norm. Taking the inverse of the resulting absolute determinant gives the
pushforward factor. These rectangular factors are the contributions from
individual blocks in a change of variables on an intertwining radical.

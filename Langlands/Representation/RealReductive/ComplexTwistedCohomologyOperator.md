# The cohomology operator for the matrix twist

For Clozel's matrix twist on `GL_n(ℂ)`, the conjugate transpose commutes with
the algebra involution `X ↦ J X* J` because `J* = J`. Applying
`matrixInvolutionTwistCompatibility` gives maps of the compact group and both
Lie algebras. The formula on real elements determines the stipulated
complex-linear differential since the elements `1 ⊗ X` span the complexification.

The group involution gives the intertwining identity in the pullback direction
by evaluating the original equation at the twisted group element. The
Harish-Chandra intertwining theorem then yields the compact and Lie identities
on each factor of the coefficient module. These identities pass to the tensor
product by the diagonal group action and the sum of the two Lie actions.
The resulting equivariant transport gives a unique operator in every degree.

The relative cohomology action is the one used by Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
1991, §3.2, printed pp. 109–110.

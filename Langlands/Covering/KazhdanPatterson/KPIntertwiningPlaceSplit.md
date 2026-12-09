# Finite and archimedean arguments of the adelic intertwining integral

Put \(S\) equal to the set of archimedean places and \(I\) equal to the
inversion set of the inverse Weyl permutation. The idempotent of \(S\) in
\(\mathbb A_K=\mathbb A_{K,\infty}\times\mathbb A_{K,f}\) is \((1,0)\).
The complementary multiplier is \((0,1)\).

`kpIntertwiningUnipotentFamily` is the family of canonical local lifts of
the Weyl inversion matrix in the restricted product of local covers.
Restriction to \(S\) multiplies the inversion coordinates by \((1,0)\).
Restriction to the complement multiplies them by \((0,1)\).
These identities follow from the corresponding identities for
`kpUnipotentLocalFamily` and the scalar multiplication formula for
`weylInversionMatrix`.

The kernel evaluates a function \(f\) at the product of the inverse
rational Weyl lift, the unipotent lift, and the right argument. Choose
local families \(a,b\) whose images are the inverse Weyl lift and the
right argument, respectively. Using
`borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily`, this entire
product is the image of \(a\,u(x,y)\,b\), where \(u(x,y)\) is the family
of unipotent lifts. Restricting the product to each set of places gives
two images whose product is the original argument. In
`kpBorelIntertwiningIntegrand_eq_archimedean_finite` the first image
depends on the infinite coordinates \(x\), and the second on the finite
coordinates \(y\).

`kpBorelIntertwiningIntegral_eq_archimedean_finite` assumes the original
kernel is integrable for the coordinate measure. If the single-coordinate
measure identifies with \(c\,(\mu_\infty\otimes\mu_f)\) for \(c>0\), the
formula from `integral_adeleCoordinatesSplit` applies with scalar
\(c^{|I|}\). It integrates over the finite coordinates on the outside
and over the infinite coordinates on the inside. The pointwise identity
identifies the evaluation argument in the iterated integral.

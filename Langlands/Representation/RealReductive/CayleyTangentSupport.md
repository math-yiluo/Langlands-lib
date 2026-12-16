# The compact tangent and the adjacent limit sum

`IsCompactPartKernel` identifies the compact part of a Cartan with the
kernel of a form on a second Cartan in the ambient Lie algebra. For a real
root with compact inverse Cayley Cartan, the compact part of the original
Cartan is the kernel of the inverse Cayley root. Indeed, real roots vanish
on compact directions. Conversely the inverse root reads off the normal
coordinate, so every vector in its kernel is tangent to both Cartans.

If two such kernels on a common compact Cartan correspond under a compact
Weyl action on forms up to sign, the inverse of a Weyl representative maps
one compact part onto the other. `IsCompactPartKernel.conj_of_weyl` extends
this conjugation to the whole Cartans by `CompactPartConjugacy`.

Consider adjacent limits with positive systems differing in the sign of
$\beta$ on this compact Cartan. Suppose a theta-stable Cartan $h$ has
compact part $\ker\beta$. For a real root on another theta-stable Cartan
$b$ with this same compact inverse Cayley Cartan, a member of
`wallNormalFiber` would transport $\beta$ to the inverse Cayley root up
to sign by `weylRate_eq_inverseCayleyRoot_or_neg`. The preceding conjugacy
therefore makes the fiber empty whenever $b$ is not conjugate to $h$.

On connected real points, `adjacentLimitWall_zero_of_not_conj` then gives
vanishing of the sum of local regular trace densities at trivial split
character in the positive tubes based at rank-one walls of $b$. It uses
`exists_wallLogarithm` and the compact Weyl sum formula
`adjacentLimitWall_kernel`. The sum is empty, and regularity on the tube
allows cancellation of the discriminant factor. No uniqueness of the
singular root pair is needed for this local conclusion.

# A double-coset section on the simple cell

For the converse of the scalar test of Keys (1982), §3, printed p. 399, one
needs a vector vanishing at one whose integral on the nonidentity cell is
nonzero. `exists_simple_test_section` constructs a vector whose restriction
to the translated radical takes values zero and one and equals one at the
representative.

Write \(w=n^{-1}\). The embedding of \((p,x)\mapsto pwx\) lets us choose a
neighborhood of \(w\) in which any such product has \(p^{-1}\) fixing the
value one under the inducing representation. Shrink the neighborhood to
avoid the closed Borel and take a compact open subgroup \(K\) with \(wK\)
inside it. Such subgroups exist by van Dantzig's theorem, using the topology
of the affine rational point group over the nonarchimedean local field.

This choice gives the stabilizer condition for `compactDoubleCosetSection`
with value one at \(w\). Its support lies in \(PwK\), so it vanishes at one.
If its value at \(wx\) is nonzero, some \(pwx\) belongs to \(wK\). The
neighborhood condition and covariance then give value one at \(wx\).

The near-identity condition on the inducing representation follows from
`projection_near_one`. The composite of the Levi projection and the valuation
has countable image. Its kernel is closed because in ambient coordinates it
is the product of the closed radical and the compact torus level. Fibers are
translates of this kernel. By the Baire category theorem one fiber has
interior, and translation gives a neighborhood of one in the kernel. Both
the unramified character and the half modulus are trivial on the torus level.

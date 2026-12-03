# The simple-reflection kernels and images of the exceptional representation

`KPExceptionalKernelStatement` gives Kazhdan–Patterson Theorem I.2.9(c)
and (d). Let \(F\) be nonarchimedean local with a primitive \(n\)-th root
of unity, \(n\geq1\), and positive rank. Form the parameter-\(c\) cocycle
from the central Steinberg kernel and its coefficient homomorphism to
\(\mu_n(F)\) with root defects \(H(x,y)^{-1}\). Use the arithmetic Hilbert
symbol \(H\) or its inverse consistently, and the supplied diagonal law
of `steinbergKPCocycle_diagonal`. Fix a local splitting and a continuous
genuine inducing datum \(P\) with exceptional central character.

Let \(Q\) be the longest Weyl pullback of \(P\) and let \(I_0\) realize the
convergent longest standard integral. For an adjacent transposition
\(s_i\), choose a lift \(g_i\) of its permutation matrix. Use the
pole-cleared standard intertwiner \(J_i^{\rm out}\) on \(Q\) with lift
\(g_i\), and the pole-cleared standard intertwiner \(J_i^{\rm in}\) on the
\(g_i\)-pullback of \(P\) with inverse lift \(g_i^{-1}\). The source of
each simple operator and its Laurent continuation determine the
specialization as in `IsKPRegularizedIntertwinerAt`. The inverse lift
returns the incoming target to \(P\) by actual Weyl transport. The
three types of integrals use a common additive field measure and the
associated mass on the integral part of each inversion subgroup.

The identities are equalities of actual subrepresentations,
\[
 \operatorname{im} I_0=\bigcap_i\ker J_i^{\rm out},\qquad
 \ker I_0=\sum_i\operatorname{im}J_i^{\rm in}.
\]
The simple-root character of either reflected source at its indicated
simple root is \(|\cdot|_F^{-1}\). Its unshifted reciprocal Euler factor
is nonzero, so pole clearing preserves the kernels and images in the
source's regularized equations. In rank one the intersection is the
entire target and the sum is zero.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See Theorem I.2.9(c), (d) and proof, pp. 72–73 (PDF pp. 39–40),
and the regularized standard integral on pp. 62–67 (PDF pp. 29–34).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

# Splitting levels and Newton homomorphisms

The level in `SplitsAt` is an open normal subgroup \(N\) acting trivially
on the geometric cocharacters. The finite Tate calculation uses a splitting
field. `KottwitzFields.split` passes from the first condition to splitting
over \(L=K^N\), inside the given separable closure \(K\).

The perfect lattice pairing first gives triviality on characters. Pass to
the compositum of \(L\) with a finite Galois splitting field. Every element
of the relative Galois group lifts to an automorphism of \(K\) fixing
\(L\). Compatibility of character extension with restriction of automorphisms
and injectivity after extension show that the relative action is trivial.
The splitting criterion by descent of characters now applies. Conversely,
the fixing subgroup of a finite Galois splitting field acts trivially on
cocharacters by surjectivity of extension. This supplies `exists_level`.

Restriction identifies \(\Gamma/N\) with \(\operatorname{Gal}(L/F)\).
Using that identification to reindex the sum and equivariance of extension
proves `norm_eq`. When \(M\le N\), the action on cocharacters is constant
along each fibre of \(\Gamma/M\to\Gamma/N\). Each fibre has cardinality
\([N:M]\), so `SplitsAt.norm_refine` multiplies the norm by this index.
The transition on the points of the pro-torus is raising to this same
power. Thus `SplitsAt.eval_refine` identifies the resulting evaluations
on every point of the pro-torus. These comparisons are the change of
level needed in the construction of the torus isocrystal map.

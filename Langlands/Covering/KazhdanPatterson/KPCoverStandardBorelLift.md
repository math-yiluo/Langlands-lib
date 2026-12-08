# The unipotent lift in the standard Borel presentation

The parabolic at `kpBorelIndex` and the singleton block parabolic have the
same unipotent radical as an embedded subgroup of \(\mathrm{GL}_r\). The proof
uses `range_iU_comp_p_blockIndex` for the standard family and the represented
block unipotent functor for the block parabolic, then evaluates both subgroup
functors at the adele ring.

Over a number field \(K\), let \(D\) be restricted-product cocycle data for
the tame linear levels, with a commutative coefficient group \(A\) satisfying
\(a^n=1\) for every \(a\in A\) and a positive integer \(n\).
`kpStandardBorelUnipotentLift` composes `kpBorelUnipotentLift` with the
inclusion of the first adelic image into the second.

`isUnipotentLift_kpStandardBorelUnipotentLift` uses the cover topology
`D.adelicTopology`. It assumes that the local extensions are topological
groups, that the lifted levels are open at all but finitely many places, and
that each local projection is a local homeomorphism. It also takes a rational
homomorphism \(\sigma\) projecting to the diagonal embedding of
\(\mathrm{GL}_r(K)\). The inclusion is continuous and preserves the adelic
point. Composition therefore gives a continuous lift whose projection is the
subgroup inclusion and whose restriction to the rational points of the
radical agrees with \(\sigma\).

This transports the unipotent splitting of Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series*, §I.1.3 (3), pp. 3–4,
using the upper unitriangular subgroup of the Borel in Kazhdan–Patterson,
*Metaplectic forms*, §II.1, p. 108.

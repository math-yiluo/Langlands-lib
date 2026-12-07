# Iwasawa height shifts preserve Kazhdan–Patterson inducing sections

For a fixed \(a \in \mathrm{GL}_r(\mathbb A_K)\), let \(\Delta_a(g)\) have
coordinates \(\log\|t_j(ga)\|-\log\|t_j(g)\|\), using the idele norms of the
Iwasawa diagonal. If \(p\) denotes the projection from the cover, then
`iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections` proves
that \(x\mapsto \chi(\Delta_a(p(x)))f(x)\) is a section in the same
`kpEisensteinSections` submodule as \(f\) for each smooth
\(\chi:\mathbb R^r\to\mathbb C\).

Left multiplication by an upper triangular matrix adds the logarithms of its
diagonal norms to the height vector. The two additions cancel in the
increment, by `iwasawaHeightShift_mul_left`. The lifted power center, lifted
upper unipotent, and rational diagonal torus project to upper triangular
matrices. Thus the product inherits the section's transformation laws.

Continuity follows from continuity and positivity of the Iwasawa norms.
For archimedean smoothness, the projection sends a slice through a fixed
cover element to a slice with fixed finite component. The product is smooth
there by `iwasawaHeightShiftProfile_mem_smoothFunctions` and the smoothness of
the section. For finite level, restrict to a neighborhood of the identity on
which both \(p(y)\) and \(a^{-1}p(y)a\) have integral finite components. When
\(p(y)\) has trivial archimedean component, both matrices belong to the
standard maximal compact subgroup. Right invariance of the Iwasawa norms
then gives \(\Delta_a(p(xy))=\Delta_a(p(x))\), since
\(p(xy)a=p(x)a(a^{-1}p(y)a)\). Intersecting with the neighborhood for \(f\)
proves finite level of the product. This argument uses the Iwasawa
transformation laws and the archimedean slice calculation in
`GenuineBorelIwasawaHeightSmooth`.

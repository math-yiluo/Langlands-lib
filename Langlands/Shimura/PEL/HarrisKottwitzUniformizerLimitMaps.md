# Operators on the Harris cohomology limits

Let \(L\) be an inverse system of Harris coefficient sheaves with the
power-cokernel property. For \(a\le b\), the transition \(L_b\to L_a\)
is a cokernel of scalar multiplication by \(m^a\) on \(L_b\). At the
coefficient place \(\lambda\), assume the image of \(m\) in
\(\mathcal O_\lambda\) is associated to \(\pi^e\) for \(e>0\). The limit
comparison first projects to the coefficient factor, interpolates the
intermediate powers using the exponent map \(i\mapsto ei\), then
restricts coinitially to positive indices. At reduced index \(i\), its
cone leg is the projected original limit leg at index \(i+1\)
followed by the cohomology map of the quotient by \(\pi^{i+1}\).

Under these hypotheses, take a natural endomorphism of each cohomology
diagram. If they intertwine along each comparison from original index
\(i+1\) to reduced index \(i\), they intertwine on the two limits by the
limit universal property. Tensor cancellation identifies scalar extension
to \(K_\lambda\) with first projecting to \(\mathcal O_\lambda\) and then
extending to \(K_\lambda\). The square for the extended endomorphisms is
verified on pure tensors. The resulting conjugacy gives equality of
`LinearMap.trace` on the two scalar extensions, which specializes to the
usual trace when these spaces are finite-dimensional.

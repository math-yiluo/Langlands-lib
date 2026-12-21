# Integral coordinates for split classical nilpotents

Let \(F\) be a valued field of characteristic zero. Let \(G\) be the
split symplectic group of degree \(2n\) or the split special orthogonal
group of degree \(2n+1\), in the `SplitBC` model. Write \(\mathfrak g\)
for `lieSpace`, the matrices skew for the defining Gram matrix. Use
the lattice `modelLattice` obtained by applying `latticeScale` to the
standard lattice in the defining representation.

`SplitNilWeightsStatement` asserts that for any nilpotent
\(x\in\mathfrak g\) there are an element \(k\in G(F)\) preserving this
lattice in both directions and integer weights \(d_i\) such that

* paired axes have opposite weights, \(d_{i^{\mathrm{rev}}}=-d_i\),
* \((kxk^{-1})_{ij}\ne 0\) implies \(d_i\ge d_j+2\),
* if \(z\in\mathfrak g\) and \((kzk^{-1})_{ij}\ne 0\) implies
  \(d_i>d_j\), then \(z=yx-xy\) for some \(y\in\mathfrak g\).

The last condition describes tangent directions in the original
coordinates. The weights concern the filtration, so entries with
\(d_i>d_j+2\) are allowed in \(kxk^{-1}\).

This is a derived step for the local character expansion used in
AGIKMS, Appendix D.4, pp. 188–189. It connects an integral grading for
skew nilpotents with reduction of isotropic flags. The two bounds on
weight differences are chosen for contraction of \(x\) and first-order
motion along its orbit, respectively.

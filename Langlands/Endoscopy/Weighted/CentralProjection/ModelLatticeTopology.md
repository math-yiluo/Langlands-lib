# Compact openness of the integral Lie lattice

Let \(R\) be the valuation ring of a nonarchimedean local field \(F\).
Let \(G\) be an affine group scheme over \(R\) with finitely generated
identity cotangent module. Equip its rational Lie kernel, written additively,
with a Hausdorff topological \(F\)-vector space structure.

`ModelLatticeTopologyStatement` says that the image of the integral Lie kernel
in the rational Lie kernel is compact and open. This is the subgroup
`modelLattice G F` of `HyperspecialTest`. For a smooth affine model the
finiteness hypothesis follows from `Lie.finite_identityCotangent`.

This is a topological consequence of the cotangent description
`Lie.kernelFunctional` and compact openness of the valuation ring. It gives
the compact open support condition for the integral unit test in the Lie
class comparison arising from twisted weighted descent. See J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§5.7 and 6.3, pp. 157–158
and 172, `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.

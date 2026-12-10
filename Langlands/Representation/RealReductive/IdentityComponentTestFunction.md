# Smooth tests on the identity component

`identityComponent_lieAlgebra` identifies the Lie algebras as subalgebras of the ambient real algebra. Under this identification the exponentials agree after inclusion, because both have the same image in the units of the ambient algebra.

The proof uses the criterion `contMDiffAt_iff_contDiffAt_mul_exp`. For restriction and for extension at a point in the identity component, the coordinate functions differ by composition with a linear equivalence of the Lie algebras. For extension at a point outside the identity component, multiplication by any exponential stays in its component and the coordinate function is zero. The topological support of the extension is contained in the compact image of the original topological support.

# Ambient torus conjugation on the geometric Lie algebra

Let $R$ be an affine group scheme with connected reductive base change
to the algebraically closed field $K$. `GeometricLie.center_isotropy`
places the geometric centre in the stabilizer of every fixed Lie vector.
For a matching chart for the geometric Lie algebra of $R$ and a map of
root lattices into the ambient character lattice, `LieMatchingChart.ambientAd`
composes projection to the adjoint quotient with `GeometricLie.adjointQuotient`.
By `ambientAd_eq` it acts by the usual adjoint action of any lift of this
projection.

`ambientAd_weight` computes the action on a vector of pinned weight
$\alpha$ in the root lattice. Extend the ambient point's root values to
a pinned torus point over $K$ by `roots_surjective`. This yields a lift
of the projection, hence the ambient action is scalar multiplication by
the value on the image of $\alpha$.

`ambientAd_weightSpace` applies this calculation to the actual Lie
weight space for a torus morphism over $K$. Its coordinate hypothesis
identifies the pinned points with images of torus points having the
indicated character value. Evaluate the defining weight space condition
at $K$ and transport the equality by `Lie.kernelBaseChangeLinearEquiv_adjoint`.
The result includes the root spaces for the corresponding root characters.

For a fixed ambient point, `projectRoots_lift` gives a lift whose Galois
defects are central. Those defects act trivially on the Lie algebra by
`center_smul`. Thus `ambientAd_fixed` shows that conjugation preserves
the space of Galois fixed Lie vectors.

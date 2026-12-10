# Distribution descent in real adjoint exponential coordinates

In the chart \(e(p,w)=A(p)(s+jw)\), the derivative in an orbit direction \(u\) is the infinitesimal adjoint field with parameter \(c(p,u)\) evaluated at \(e(p,w)\). The Jacobian-normalized pullback therefore kills the constant orbit derivative on tests. In these coordinates the divergence of that constant field is zero.

The test map `realAdjointSliceTestSwap` exchanges the orbit and slice coordinates. After this exchange, the box factorization theorem writes the normalized distribution as integration in the orbit variable followed by a distribution on the slice. For a linear symmetry of the slice induced by an ambient adjoint field, bracket preservation of \(A(p)\) transports the symmetry back to the ambient field with parameter \(A(p)y\). The factor inherits its infinitesimal invariance.

For the affine slice of a semisimple adjoint centralizer, elements of the centralizer commute with \(s\). Their ambient adjoint fields therefore give the linear adjoint fields on the slice. An open product neighborhood of the chart base point contains a centered orbit box times an open neighborhood in the centralizer. This gives invariant distribution descent for the local coordinates used in Wallach, *Real Reductive Groups I*, §8.3.12.

# Real roots preserved by an inverse Cayley transform

Shelstad's *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*, §3.7, uses successive inverse Cayley transforms in real roots of a root subsystem of type \(A_1^r\). For the first step, write \(L=E-F\) for the compact direction of the normalized triple. The new Cartan consists of \(Z+rL\) with \(Z\) in the original root kernel. `RealCartanRootTriple.inverseCayleyKernelProjection` recovers \(Z\) by subtracting the \(L\)-coordinate read by the trace form.

`inverseCayleyTransportTriple` extends a second root by zero along \(L\) when its positive root vector commutes with \(L\). The adjoint of the vector and its bracket with that adjoint also commute with \(L\). The normalized bracket relations put the second coroot in the original root kernel, so the same two vectors and coroot furnish the transported triple. `isRealCartanRoot_of_im_eq_zero` recovers the real-root condition from a normalized triple with real-valued weight.

`lie_compactDirection_positive_eq_zero_of_strong_orthogonality` supplies the commutation when the sum and difference of the two weights are nonzero and neither is a root. The brackets with these weights vanish by the root-space criterion.

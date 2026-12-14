# Cuspidal compression of the full adelic right action

`kpCanonicalCuspidalCompression` compresses the canonical integrated right action to the full cuspidal subspace of the canonical quotient. The operator uses Haar measure on the full adelic group, as in the restricted tensor product trace formula.

For an adelic test function on a connected reductive group, `kpCanonicalCuspidalCompression_traceClass` proves trace class of this compression. Choose a splitting of the canonical split torus. The full cuspidal spectral theorem `groupSchemeFullAEL2CuspidalSpectral` gives trace class on the positive-torus model. The linear isometric equivalence `fullAEL2CuspidalEquiv` intertwines the right actions. Composing with the isometric inclusion into the ambient canonical space allows the isometry to pass through the Bochner integral. This identifies the ambient operator on each cuspidal vector with the transported integrated action. Orthogonal projection then returns that action on the cuspidal subspace. Trace class follows by the operator ideal property.

`kpCanonicalIntegratedAction_fixed` uses continuity of orbit maps and left invariance of Haar measure to show that a left translation fixing the test fixes the whole image of the ambient operator. These two properties permit application of the linear trace weight calculation to full adelic tests.

# Minimal Jacquet nonvanishing for finite central covers

`coverJacquetModule` is the quotient of the compact-finite smooth vectors by
the span of the actions of the complex nilradical. The actions are pulled
back from the cover to the ambient complex Lie algebra. For a minimal
parabolic pair of an inner-type real reductive group,
`coverJacquetModule_nontrivial` proves this quotient is nonzero for an
admissible irreducible unitary Hilbert representation of the cover.

The proof uses the radial differential argument for Jacquet nonvanishing
in Wallach, *Real Reductive Groups I*, §3.8. The compact-finite vectors
have a finite-dimensional generating subspace stable under the compact Lie
algebra and the enveloping center. In its enveloping degree filtration,
choose the first piece from which the nilradical recurrence holds. Use a
basis of the generating subspace for the left vectors and a basis of that
filtration piece for the right vectors of the radial coefficient matrix.
The derivative acts on the right vectors and increases the degree by at
most one. The radial filtration estimate bounds each entry of the derivative
by a constant times the sum of absolute values of entries of the matrix.

If the nilradical span is the whole module, every entry of the matrix
decays faster than any exponential. Gronwall's inequality from a terminal
point back to \(s_0>0\), followed by the limit as the terminal point tends
to infinity, gives zero at \(s_0\). The filtration estimate then gives zero
for the diagonal coefficients of all generators at every \(s_0>0\). By
continuity they vanish at zero, where they are the Hilbert norms squared.
Thus the generating space and the compact-finite module would be zero.
Density of compact-finite smooth vectors in the nonzero irreducible Hilbert
space rules this out. The density proof uses compact representative
vectors and their smoothness by admissibility.

# Finite orthogonal decomposition of a unitary Hilbert representation

`Langlands.RealReductive.UnitaryFiniteLengthDecompositionStatement` applies to
an admissible unitary representation of a linear real reductive group. Given
its Harish-Chandra module and the descending chain condition on the
`(𝔤_ℂ, K)`-stable subspaces, it gives a finite family of closed irreducible
invariant subspaces. The subspaces are pairwise orthogonal and their algebraic
sum is the full Hilbert space. The empty family accounts for the zero
representation.

This is the descending chain argument applied to the analytic comparison in
Wallach, *Real Reductive Groups I* (1988), Theorem 3.4.9 and the proof of 3.4.10,
printed p. 85, and the proof of Theorem 3.4.11, printed p. 86. Each closed
invariant subspace is the closure of its Harish-Chandra vectors and the
orthogonal complement of a closed invariant subspace is invariant. Thus the
chain condition holds on closed invariant subspaces and repeated orthogonal
splitting terminates.

Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.

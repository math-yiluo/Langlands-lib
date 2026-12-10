# Finite orthogonal decomposition

`Langlands.RealReductive.unitaryFiniteLengthDecomposition` proves
`UnitaryFiniteLengthDecompositionStatement`. The proof uses the descending chain
argument underlying Wallach, *Real Reductive Groups I* (1988), Theorems
3.4.9–3.4.11, printed pp. 85–86.

Taking Harish-Chandra vectors sends closed invariant subspaces to
Harish-Chandra submodules by `harishChandra_comap_invariant`. This map is
strictly monotone because `topologicalClosure_map_comap_harishChandraSpace`
recovers each closed invariant subspace from its image. The descending chain
condition therefore transfers to closed invariant subspaces.

The proof uses well-founded induction on a closed invariant subspace \(V\).
When \(V=0\) the family is empty. Otherwise a minimal nonzero closed invariant
subspace \(A\) contained in \(V\) is irreducible. Unitarity makes
\(V\cap A^\perp\) invariant, and this subspace is strictly contained in \(V\)
since \(A\) is nonzero. The orthogonal projection onto \(A\) gives the
algebraic sum \(V=A+(V\cap A^\perp)\). Prepending \(A\) to the family provided
by the induction hypothesis yields the required orthogonal family for \(V\).
Taking \(V\) to be the full space gives the theorem.

Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.

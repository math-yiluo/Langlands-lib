# Irreducible constituents of unitary restriction at finite index

Consider a descending sequence \(C_n\) of closed invariant subspaces for the
subgroup. Its intersection \(I\) is closed and invariant. Unitarity makes
orthogonal complements invariant, so the subspaces \(D_n=I^\perp\cap C_n\)
and \(D_n^\perp\) are invariant. Completeness gives orthogonal projections
onto closed subspaces. The union of the increasing sequence \(D_n^\perp\)
is dense because \(\bigcap_n D_n=0\).

The finite generation theorem `isFinitelyGeneratedAtFiniteIndex` chooses
finitely many vectors in this union that generate the ambient Hilbert
space as a closed invariant subspace for the subgroup. All these vectors
lie in one \(D_n^\perp\), so \(D_n^\perp\) is the ambient space and \(D_n=0\).
Orthogonal decomposition inside \(C_n\) gives \(C_n=I\).
This rules out infinite strict descent and gives a minimal nonzero closed
invariant subspace. The inclusion into the ambient space maps its closed
invariant subspaces to closed invariant subspaces, so minimality proves
irreducibility of its restricted action.

The proof uses the abstract Hilbert-space argument in
`FiniteIndexUnitaryGeneration`. Finite-index restriction in the reductive
admissible setting is treated by Borel–Wallach (2000), II.5.5, printed p. 42.

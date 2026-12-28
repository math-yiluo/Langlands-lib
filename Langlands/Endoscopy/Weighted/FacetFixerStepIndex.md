# A finite stabilizer for one step between full fixers

This is an internal construction from `FacetFixerSteps` and the residual
actions of `FacetModelPieces`. It computes an intersection index relevant to
the Levi factor in Waldspurger, *Endoscopie et changement de caractéristique*
(2009), §6.9, formula (14), p. 1807.

Let \(M\) be a residual group with actions on the grades at \(v\).
`Residual.stepStabilizer M e w` consists of the elements preserving, in
both directions, the subsets `t.allowed w d v s` for every pair of depths
\(d,s\) satisfying the two grid implications of `NoCrossing.exists_cut`.
It is a subgroup by the action laws. Its definition uses just the common
transport, grid, positions and residual action.

Assume the good prime, rank, normalization and realization hypotheses of
`comap_stepStabilizer`. Take two positions with no crossing on a positive
grid denominator for the coordinates. For a reduction \(U\) at \(v\),
the preimage under \(U.\mathrm{red}\) of this subgroup is \(K_v\cap K_w\)
viewed inside the full fixer \(K_v\).

Indeed, an element of \(K_v\) already preserves the lattices at \(v\).
If its reduction belongs to the stabilizer, choose a testing depth \(s\)
for each \(d\). Equivariance and `Gridded.detect` give preservation of
the lattice at \((w,d)\) inside that at \((v,s)\). Vectors outside the
latter stay outside it. The valuation height already vanishes at \(v\),
so `FixesRational.fixesRational` gives membership in \(K_w\). Conversely,
lift any grade element to the lattice using surjectivity of reduction.
Preservation of both lattices implies preservation of the specified
support condition by the same detection lemma.

Surjectivity of \(U.\mathrm{red}\) now gives `relIndex_eq_stepStabilizer`,
\[
[K_v:K_v\cap K_w]=[M.H:\mathrm{stepStabilizer}(M,e,w)].
\]
This calculation includes all components of the full fixer.

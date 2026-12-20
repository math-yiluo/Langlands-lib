# Symmetry from integration on regular orbits

AGIKMS (arXiv:2410.13504v3), Remark 1.6.2 on pp. 22–23 and Appendix D.3
on p. 183, motivate using the regular terms of the germ expansion with
tests invariant under an outer action. `OrbitSymmetryStatement` is a
derived criterion for the symmetry in `GermModel.Symmetry`.

Work over a nonarchimedean local field of characteristic zero with a germ
model \(A\) and a locally compact, σ-compact, Hausdorff nonarchimedean
group \(G\) as in the statement. For a point \(x\) of the representation
space, `InvariantOrbital G x D` requires the orbit in its subspace topology
to be locally compact and second countable. It requires a measure there
which is finite on compact sets, invariant under \(G\), and gives \(D\)
by integration of the restrictions of ambient Schwartz–Bruhat functions.

Suppose the action is continuous. Let \(E\) be a continuous linear
involution intertwining the action with its twist by a topological group
automorphism \(c\). Assume \(E\) preserves the Fourier pairing and its
inverse intertwines the inverse chart with \(c^{-1}\) near the identity.
For each regular index \(r\), require `InvariantOrbital` at \(x_r\) for
the regular distribution and \(E x_r\in G x_r\). Then \(A\) has symmetry
under \(c\). In particular every regular distribution is invariant under
pullback by \(E^{-1}\). The criterion leaves preservation of the individual
regular orbits and realization by invariant measures as hypotheses.

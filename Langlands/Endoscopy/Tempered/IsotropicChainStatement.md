# Simultaneous reduction of isotropic subspaces

`Langlands.Endoscopy.Tempered.IsotropicChainStatement` extends the
successive line reductions of
`Langlands.Endoscopy.Classical.IsotropicFlagReduction` to a chain of
subspaces given directly. The intended application is the positive
filtration of a skew grading in the local character expansion argument
for AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Appendix D.4, pp. 188–189.

Let `C` be `IsotropicFlagCoordinates` for a group acting linearly on
\(F^N\) and preserving an \(\varepsilon\)-Hermitian form \(B\).
Write \(E_m\) for the span of the first \(m\) standard vectors with
indices starting at zero. The coordinates have \(r\) outer pairs.
For \(j<r\), orthogonality to the \(j\)-th standard vector means the
coordinate at \(N-1-j\) vanishes.

Assume `C.ReducesLines K` for a subgroup \(K\). At step \(j<r\) this
allows any nonzero isotropic vector with the first \(j\) pairs zero to
be moved into \(E_{j+1}\) while preserving each \(E_l\) for \(l\le j\).
Also assume the middle subspace, where all \(r\) outer pairs vanish,
has no nonzero isotropic vector.

Let \((S_i)\) be any family of pairwise comparable subspaces, each
totally isotropic for \(B\). Then a single \(k\in K\) carries every
\(S_i\) onto some \(E_m\) with \(m\le r\). The Lean conclusion expresses
this as a membership equivalence for each vector in the ambient space.

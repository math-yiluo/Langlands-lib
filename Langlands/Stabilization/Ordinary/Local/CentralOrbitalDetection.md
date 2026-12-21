# Central perturbations and detection of orbital germs

In *A stable trace formula III*, §3, pp. 30–31 and 35–38, Arthur
compares orbital germs on a locus of strongly \(G\)-regular elements in
a Levi. A regular index of the Levi itself may lie outside that locus.
`CentralOrbitalDetectionStatement` is a criterion for using such a smaller
locus to test vanishing. It is derived from the orbital integrals of
`Langlands.Endoscopy.Global.LocalOrbital`, with discriminant
normalization as in Arthur, *A stable trace formula I*, §1, pp. 17–18.

Use `LocalTestData` at a place of a number field. Let \(p\) map the
componentwise strongly regular indices to a topological space of class
invariants. For a subset \(R\) of the indices, `CentralApproach` requires
that each index \(a\) admit translates \(za\) in \(R\) for \(z\)
arbitrarily close to the identity and \(p(za)\) arbitrarily close to
\(p(a)\), simultaneously. The multiplier must commute with all points
both over the local field and after passage to its algebraic closure.
It can lie in the full center of the component, beyond the subgroup
prescribing the central character.

For an index \(a\) on a component \(M\), `shiftedIntegral` uses the
original measure on \(M_a\backslash M\) to integrate
\(f(zx^{-1}ax)\). `ShiftContinuous` asks for continuity at \(z=1\)
for each fixed \(a,f\). Assume this continuity, convergence of the
orbital integrals, coherence of measures and `CentralApproach`. Then
vanishing on \(R\) near \(c\) implies vanishing near \(c\) on all indices,
both for invariant tests and for stable tests with any family of rational
orbit representatives. Neighborhoods here are pulled back along \(p\).

At a finite place the statement also gives the continuity hypothesis
directly. In fact, on each component all sufficiently small left
translations preserve a fixed test at every argument. The geometric
approximation condition on \(R\) remains a separate input at every place.

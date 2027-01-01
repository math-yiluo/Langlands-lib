# Root reflections at a special base point

`rootReflection` proves `RootReflectionStatement`. Fix a maximal split
torus $a:T\to G$ whose geometric points lie in the chart torus. If there
are no relative roots, `relativeRootReflectionExistence` supplies the
reflection data and the condition on representatives is vacuous.
Otherwise `Chart.mem_relativeRoots_iff` gives a chart root restricting to
a relative root. The rank bound and `WaldspurgerGood` then exclude residue
characteristic two by `not_dvd_two_of_good`. The frame identifies the
residue characteristics, so the local field has odd residue characteristic.

Choose a valid building assignment with unramified descent by
`bruhatTitsCompletionCertificate`. The results `kpAdjointCompatible` and
`kpLatticePoint` give adjoint equivariance of the Lie lattices and separation
of building points at rational depths. Thus any element of the adjoint
kernel fixes the reduced building by `smul_eq_of_adjoint_eq_one`.
The full chart fixer is compact by `fullFixerTopology`.

To locate this fixer, combine `facetChevalleyDescent` with
`kpSplitChevalleyLattices` by `facetTameSplitFullLattice_of_chevalley`.
This gives the Lie lattice formula on all vectors over the tame splitting
field. Apply `exists_aligned_fixer_of_splitLattices` with this formula and
`kpLieGaloisTransport`. It supplies a rational element $g$, an apartment
point $x$ and an isomorphism $b:T\simeq S$ with the datum's torus. The full
chart fixer is the compact stabilizer of $g x$, and the given torus map
is $a=\operatorname{Int}(g)\circ i\circ b$, where $i:S\to G$ is the
building datum's inclusion.

Compose with $b^{-1}$ to put the torus identity in the direction required
by `Chart.rootReflections_of_apartment`. That theorem uses specialness of
the base to obtain the Weyl action of each reflection from unipotent
fixers. It lifts this action by wall reflections fixing the directions
orthogonal to the root. Their factors give generators in the corresponding
`Chart.rootFixers` after conjugation by $g$. This supplies the required
representatives with their original coroot data.

# Reduction of the Hermitian test orbit via phase space

The reduction hypothesis `HasFramePhaseReduction σ c` concerns permutations of
phase points. For a positive scale $t$ and a real functional $u$, it asks for
$$
  N(u,0) A(t) = \gamma A(s) k, \qquad s \ge 1,
$$
where $A$ is `framePhaseScale` and $N$ shears the frequency coordinate
by `frameModulationShift`. Here $\gamma$ belongs to the subgroup generated
by `framePhaseRotation` and the diagonal rational shears `frameRationalShear`.
The remainders $k$ must belong to a single set with `HasFramePhaseBounds`.
This formulation comes from the phase actions in `HermitianWignerPermutations`
and the reduction required by `HasReducedFrameTests`. The factorization
itself is a hypothesis.

For an involution of the second kind on a simple algebra and an invertible
level, `HasFramePhaseReduction.reducedTests` proves `HasReducedFrameTests`
for every lattice. `exists_frameWignerLift` lifts each rational word by
subgroup induction, using the Fourier and modulation covariance identities
and their compatibility with products and inverses. The real modulation
is in radians on tests, so the phase reduction is applied to $u/(2\pi)$.
If $g$ lifts $\gamma$ and $D$ is the initial test transformation, the
permutation $\tau(s)^{-1}g^{-1}D$ acts covariantly with $k$ by cancellation.
It therefore lies in the block of `HermitianWignerUniform`.

The group is the permutation group of the Wigner test space with the
auxiliary `blockTopology`. The block is compact, and
`HasFramePhaseBounds.local_bound` gives local box domination for the
orbit of each box test. Evaluating permutations on this test gives the
required transformation laws with scalar phase one. No choice of a
homomorphic lift of the rational subgroup is needed.

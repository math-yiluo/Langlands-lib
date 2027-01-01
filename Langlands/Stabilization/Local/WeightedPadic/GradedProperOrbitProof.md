# Twisted traces on nonleading compact orbits

`properOrbit` proves `TraceImage.Graded.Cells.ProperOrbit` for the compact
orbit model and normalized coinvariants of `GradedMackeyCells`. Let $C$ be the
chart for the target Levi $L$ and $D$ the chart for the inducing Levi $N$.
Assume the class is fixed and nonleading, with $\dim N\leq\dim L$.

1. `OrbitPosition` chooses an ordinary intersection representative $z$ in
   the class. The image of its stabilizer in $L$ is the target intersection
   parabolic. The fixed-class equation supplies a twisted origin in $L$
   normalizing this parabolic on points.
2. `OrbitFull` proves that the intersection Levi has strictly smaller dimension
   than $L$. Otherwise ordinary conjugation would identify the original Levis,
   and contraction in the two parabolics would give the twisted transport
   making the class leading.
3. `OrbitChart` realizes the stable parabolic by a measured chart of the same
   Levi dimension as the intersection. Its origin differs from the projected
   translator by a parabolic element. `orbit_base` lifts that difference to
   the stabilizer and returns to the original representative $x$.
4. `OrbitCuts` acts by clopen indicators on the actual compactly induced
   sections and descends the action to radical coinvariants. The identity
   `AtOrigin` ensures the normalized twisting operator respects the fiber at
   the identity coset after translation by the new chart origin.
5. `OrbitImprimitivity` recovers sections from this fiber and proves its
   admissibility. `OrbitFiber` uses contraction to remove the smaller
   parabolic's radical and supplies the normalized action and twisting operator.
   `OrbitInductionTrace` evaluates the twisted trace by a finite-dimensional
   diagonal computation and the chart integration formula. The distribution
   obtained on the smaller Levi is covariant. If it is nonzero, covariance
   forces triviality of the character on the fixed center, and the norm
   condition follows by restriction. If it vanishes, its induction vanishes.

The argument uses the admissibility and operator identities built into
`OrbitTrace`. They suffice for arbitrary inducing data and endomorphisms as
in the statement, with no invertibility or irreducibility assumption. The
calculation is internal to one compact orbit and uses no twisted Mackey trace
formula or distributional trace-image theorem.

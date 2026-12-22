# Geometric cases for descent at a regular argument

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.1–2
(p. 147), §5.4 (pp. 151–155) and §6.1 (p. 158), separates noncompact
arguments, compact arguments with ramified connected centralizer at the
prime-to-\(p\) part, and the unramified calculation. `DiagramArgument`
specifies a realization of the twisted group and rational diagrams for
the chosen Levi. Its `Descent` condition gives sufficient geometric
inputs for these cases at one regular generator. The auxiliary groups
are those of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.4.2–4, pp. 301–304.

* In the noncompact case the rational frames give the geometric torus
  equations by `DiagramRemovalStatement`. `DiagramCompactnessStatement`
  then rules out a unit hit on the main transfer. `CentralLift.projection`
  provides the projections used to exclude the translated auxiliary
  evaluations.
* In the compact case one supplies a decomposition
  \(\gamma=u\epsilon=\epsilon u\) with the conditions in `DiagramJordan`.
  `Ramified` asks for a cover on matching rows meeting the unit once the
  unipotent factor has been removed in the same frame. `cases_of_descent`
  obtains this lift by `DiagramRemovalStatement`. At each auxiliary node
  it retains the separate alternative of empty support or a ramified
  comparison on the central translates allowed by the height.
* `Integral` uses a representative with \(\epsilon\) in the unramified
  unit. It includes `WaldspurgerGroupBound` for the diagram group and
  `HasFixedRegularDirection` on its reference torus. If
  \(\sigma(\gamma)=z_\sigma\gamma\), then
  \(u\sigma(\epsilon)=z_\sigma u\epsilon=u z_\sigma\epsilon\) by
  Galois invariance of \(u\) and centrality of the cocycle image.
  `DiagramJordan.rational_part` cancels \(u\). The resulting equation
  and prime-to-\(p\) torsion give an unramified diagram by
  `DiagramUnramifiedStatement`. The remaining input is the construction
  of a `CompactCover` from such a diagram.

`cases_of_laurent` passes these alternatives to regular descent. It uses
`RamifiedSupport.cancelled` even when the main diagram locus is empty.
For `RegularGeometry` it specializes the two Laurent series identities
at the common bound \(N\) and applies `cases_of_models`. The conditions
\(2<p\), `WaldspurgerGood N p` and weighted facet independence are
explicit, independently of the diagram group bound.

The choice of representatives and the geometric constructions in
`Descent` are hypotheses. In particular, failure of integrality for a
given representative does not decide ramification of its centralizer.

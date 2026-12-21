# Projection of fixed grades and nearby weight fibres

`PullbackStatement` expresses the lattice comparisons behind the test
functions of Waldspurger, *Endoscopie et changement de caractéristique*,
§2.8 (1)–(3) and §2.10, proof of Lemma 2.10.2
(`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
It is a coordinate formulation using [FacetReduction](FacetReduction.md)
and the incidences of [FacetFixed](FacetFixed.md).

Let $(w,s)$ be in the closed cell of $(v,d)$. Both positions satisfy the
fixed point equations. The hypotheses on the two leading maps put their
images in the respective fixed grades. `Gridded` requires every finite
valuation of a toral or root coefficient of a rational vector to belong
to the grid of the cell. The monotonicity lemmas for `Gridded` and
`Transport.Grid` allow either chart's denominator to be replaced by a
common multiple. `Chart.Coordinates.common_grid` takes the product
of two prime-to-characteristic denominators and proves that it works
for both fields and the shifts, given the finite weight image.

`ClosureAt` asks that the lattice at $(v,d)$ be contained in the one at
$(w,s)$ and that within the latter it be detected by `allowed` on the
grade. This set requires zero at every decreased cut. On the smaller
lattice, `project` must recover the starting reduction. It keeps exactly
the coordinates at unchanged cuts. This defines a map of the fixed sets
because the shift under any operator is the same at the two positions.
Consequently an old grade test $f$, extended by zero outside its lattice,
can be evaluated at the closure point using
$\mathbf{1}_{\mathrm{allowed}}(f\circ\mathrm{project})$. Under `ClosureAt`,
`ClosureAt.test_eq` proves this formula for complex-valued tests by
splitting according to membership in the two lattices. In the larger
lattice the allowed set detects membership in the smaller one, where
the projection identity applies. This also covers an open endpoint.
In a single coordinate `CutClosure.val_iff`
and `CutClosure.strict_of_ne` prove the required implications between
valuation bounds, including infinite valuation.

For `MoveAt` the roles reverse. Start at $(w,s)$ and assume
$(v,d)=(w+\delta\mu,s+2\delta)$ for $\delta>0$, with the same closure
incidence as before. The new lattice is smaller. For a residue $X$ of
weight two the statement requires that membership in the translate by
$X$ of the higher weights correspond to the single new reduction value
`project` of $X$. `Transport.step_fibre` proves the grade calculation.
The toral part vanishes, the roots below weight two vanish, those of
weight two agree with $X$, and the remaining roots are unrestricted
within the fixed grade. Under `MoveAt`, `MoveAt.test_eq` proves equality
of the inflated characteristic functions of the coset and singleton.
On the new lattice this is the fibre equivalence. Outside it both
functions vanish by the same equivalence and the lattice inclusion.

The sets, projection and singleton use only the transport and position
data. Hence the same finite tests work in both fields when the hypotheses
hold on both sides. No orbital distributions occur in the comparisons.

# Upper endpoints in rational facet coordinates

`EndpointGridStatement` is a rational linear formulation of the endpoint
argument of Waldspurger, *Endoscopie et changement de caractéristique*,
§2.4, pp. 20–22, Lemmas 2.4.1 and 2.4.2
(`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).

In split coordinates use the rational apartment times the depth line as
$V$. Take the forms $A_t(v,r)=r$ and $A_i(v,r)=r-\alpha_i(v)$ for the
roots of the subsystem. The calculation takes place in the full split
apartment. Restricting to fixed points of a descent action requires a
separate argument, as does preserving prime-to-$p$ denominators.

For positive $e$, `CutClosure` keeps the new cut between the floor and
ceiling of the old cut on $e^{-1}\mathbb Z$. In particular a cut on the
grid stays fixed. `CellClosure` imposes these closed strips for every cut. Mutual incidence `SameCell` preserves the sign of
every comparison with every grid value. This uses all the split valuation
walls. It allows a refinement of the arrangement in §2.4, which retains
only walls coming from nonzero inertia eigenspaces.

The asserted maximum of the distinguished coordinate on the closed cell
lies on $(Ne)^{-1}\mathbb Z$, where $N>0$ depends only on the forms and
the distinguished index. It bounds the initial depth by reflexivity. The
maximizing point is a vertex modulo the common kernel. In `IsVertex`, a
direction fixing all wall equalities at that point must fix all the cuts.
This form of the assertion allows central directions in the apartment. Every
rational number strictly below the maximum is exceeded inside the original
cell, even if the maximum itself occurs only on the boundary. This last
clause characterizes the upper endpoint without a topological choice of
compactification or a quotient by the central directions.

The formulation uses rational cuts and allows arbitrary finite families
of rational linear forms. It does not assert the further prime-to-$p$
conclusion of the source, which uses hypotheses on root relations. The
integer grid suffices for the decreasing integer distance in the depth
induction. The module states the endpoint theorem and proves reflexivity
of the closure relations.

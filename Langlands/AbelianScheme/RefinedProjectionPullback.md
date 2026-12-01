# Corrected pullback of refined projection pullbacks of abelian schemes

Let \(R\) be a local Artinian \(\mathbb Q\)-algebra and \(I\subset R\) an ideal
with \(I^2=0\). Consider abelian schemes \(B,B'\) and smooth separated schemes
\(Q,Q'\) over \(R\), with actual morphisms of schemes \(p\colon Q\to B\) and
\(p'\colon Q'\to B'\) over \(R\) (in the application, projections of
products). Let \(p_0\) and \(p'_0\) be
morphisms of the square-zero reductions (base change to \(R/I\)) that reduce
\(p\) and \(p'\). Let \(n_B\colon B'_0\to B_0\) and \(n_Q\colon Q'_0\to Q_0\) be
morphisms of the reductions over \(R/I\) with \(p_0\circ n_Q=n_B\circ p'_0\)
(maps are composed from right to left).
Choose finite affine covers of the four schemes, compatible chart
assignments for \(p\), \(p'\), \(n_B\), finite affine refinements \(V_1\) and
\(V_1'\) of the covers of \(Q\) and \(Q'\), and a chart assignment from
\(V_1'\) to \(V_1\) compatible with \(n_Q\).

`refinedProjectionPullback_reduced` states that on degree-one de Rham
cohomology, the following two maps from the first de Rham module of \(B\) on
its cover to that of \(Q'\) on \(V_1'\) agree:

- the corrected pullback along \(n_B\) (`reducedSchemePullbackH1`), then
  pullback along \(p'\), then refinement to \(V_1'\);
- pullback along \(p\), refinement to \(V_1\), then the corrected pullback
  along \(n_Q\).

## Proof

The pullbacks along \(p\), \(p'\) and the two identity refinements are the
corrected pullbacks along the reductions of these actual morphisms
(`reducedSchemePullbackH1_eq_schemePullbackH1`). Corrected pullbacks compose
(`reducedSchemePullbackH1_comp`), so the two sides are the corrected
pullbacks along \(n_B\circ p'_0\) and \(p_0\circ n_Q\), which are equal
(`reducedSchemePullbackH1_congr`). The two composite chart assignments may
differ. For an abelian target the corrected pullback does not depend on that
choice (`reducedPullbackH1_eq_of_chartChoice`).

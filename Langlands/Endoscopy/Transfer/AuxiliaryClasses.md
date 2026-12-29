# Projecting stable representatives on strong rows

`Langlands.Endoscopy.Transfer.AuxiliaryClassesStatement` concerns the projection
$\pi:J\to H$ of an auxiliary extension, with its compatible twists. Work over
a characteristic-zero field, with norm data from $G$ to $H$. Let $p$ be a
regular point upstairs such that $\pi(p)$ satisfies `NormData.Strong`.
The geometric classes here use twisted conjugation over the algebraic closure.

* For every regular $q$ geometrically conjugate to $p$ and every projection
  model at $q$, the neutral centralizer points downstairs are the entire
  rational twisted centralizer of $\pi(q)$.
* Projection bijects the rational points of the geometric class of $p$ with
  those of the geometric class of $\pi(p)$.
* For every finite transversal of rational orbits in the class of $p$, a
  rational point $y$ downstairs belongs to the class of $\pi(p)$ exactly when
  it is rationally twisted conjugate to the projection of a unique member of
  the transversal. The conjugating element need not be unique.

These are internal consequences of the norm and auxiliary extension geometry.
`NormData.target_torus` identifies the full centralizer downstairs as a torus,
so its neutral points exhaust its rational points. By
`Auxiliary.fixes_of_project_fixes`, geometric stabilizers downstairs lift to
stabilizers upstairs. This gives injectivity within the geometric class. A
geometric conjugator downstairs lifts over the algebraic closure. Its Galois
coboundaries then fix the point upstairs, making the conjugate rational. This
proves surjectivity. `lift_conj` reflects rational conjugacy and gives the
transversal assertion. The result explains the centralizer and target indexing
conditions in `Exponential.Row` at the group level. It does not compare measures.

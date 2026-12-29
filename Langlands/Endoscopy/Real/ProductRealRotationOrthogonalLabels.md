# Labelling the full orthogonal extensions

Let $\pi$ be irreducible and unitary and fix one unitary lift $U$ over a semidirect product by $\mathbb Z^\times$. For every lift $U'$ on the same space, `boundedExtensionTwist` gives a unique character $\nu$ of the component group such that

$$
U'(g,a)x=\nu(a)U(g,a)x.
$$

This is precisely equality with `U.twist ν`, by extensionality of the actions. Thus `UnitaryLift.twistEquiv` parametrizes the lifts by all component characters.

Fix a bicontinuous rotation model $M$ and an extension $V$ of $\pi$ to the full real orthogonal group on the original space. `determinantEquiv` transports this parametrization using `M.liftEquiv`. At $g$ with determinant the real image of $a\in\mathbb Z^\times$, the action at $\nu$ is $\nu(a)V(g)$. Indeed, write $g$ in the chart assembly coordinates and recover its sign from the determinant. This calculation also proves `determinantEquiv_independent` for two complex charts over the same real chart, with the same reference extension.

For a representative of an oriented class $X$, `orthogonalLabels` first sends an extension label $\rho$ of the dual centralizer character to the elliptic torus extension `extensionEquiv Y z X ρ` and then takes its component character. The latter step is bijective by `ellipticExtensions` since the shifted exponent vanishes at the distinguished index. Composing with `determinantEquiv` gives a bijection onto all full orthogonal lifts. Irreducibility and unitarity here follow from `oriented_discreteTerm` and the compact Cartan hypothesis.

Twisting $\rho$ by $\nu$ multiplies the resulting action at $g$ by $\nu(a)$, by the corresponding twist formula on the torus. `orthogonalLabels_trace` gives the integrated twisted trace of the labelled lift at the chart component representative. It is the trace for the reference lift multiplied by the component character of the torus extension at the chosen sign. The proof pulls the labelled lift back to the semidirect product and uses `orientedTrace_twist`. The parametrization still requires a choice of reference lift for $X$.

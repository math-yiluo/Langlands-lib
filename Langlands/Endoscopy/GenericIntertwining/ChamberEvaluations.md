# From chamber evaluations to the two Whittaker equations

`PairAssembly.WeylWeights.ChamberEvaluations` chooses a single family of linear forms for each chamber. The endpoint families are prescribed. Each chamber has multiplicity one at zero and a section on which its form at zero equals one. This section is shared across incident edges. For each adjacent step away from the initial chamber, `edge` asks for the two `WallEvaluations` on the flat extensions of the chosen sections. The two scalar tests can be calculated on sets accumulating at different points. Each point lies in a preconnected neighborhood of zero on which the endpoint forms are analytic on flat sections.

## Argument

`AdjacentData.pictures` supplies the flat pictures from the heights. For `aligned`, a positive crossing weight has its required duality by `centered`. A negative weight occurring in the first chamber is absent at the initial chamber. Signed exchange with that chamber puts its negative among the positive weights, so reversing the duality there gives the required equivalence. Height regularity and meromorphy now allow `WallEvaluations.tests` on each edge. The two endpoint forms already coincide with the assigned chamber forms. Both alignments are identities and the scale is the prescribed wall scale.

`ordinary_of_evaluations` applies the aligned gallery argument to the Jacquet line. For the ambient operator $R$ on the specialization at zero it gives $\Omega_w\circ R=\Omega$. In `exceptional_of_evaluations` the chamber tests have endpoints from `jacquetBack` of the residual line. The result on the original self-lift is $\Omega_w\circ R=\Omega_\epsilon\circ L(\epsilon)$, where the target form is transported by `Conjugator.target`. The source on the right is translated to the conjugated parabolic before evaluation.

## Scope and provenance

This is a sufficient criterion for AGIKMS v3 (arXiv:2410.13504), §1.7 pp. 24–25, Theorem 1.8.1 and §§2.1–2.3 at the base conductor. It uses the distinction between the same-Levi and Weyl normalizers in Appendix A.6 and §1.7. The ordered scalar comparisons use the revised §2.6 (S1′) convention through the forward and dual words. Both the inverse Weyl constant and gamma factors there use the opposite character. In (S2′) the inverse Weyl constant instead uses the original character, so that calculation would require an additional sign comparison.

The normalized products and reflection argument have their model in Arthur, *The Endoscopic Classification of Representations* (2013), §2.3, (2.3.8)–(2.3.10) and Proposition 2.3.1. The criterion assumes the `AdjacentData` hypotheses, including centered decompositions, heights, meromorphic entries and reflected pairings at accumulating parameters. Signed chambers, accumulating product identities, equivariance and generic representation conditions on the specified accumulating sets, the scalar comparisons and the stated transport and Jacquet data remain inputs.

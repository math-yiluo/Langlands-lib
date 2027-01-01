# From component integral models to marked rows

`ComponentIntegralRowsStatement` is a conditional reduction for the component-tempered formulation of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), Lemmas 6.3.1, 6.4.2 and 6.4.3, Theorem 6.5.1 and Corollary 6.5.2. It supplies the `ComponentOneDiagram` branch of the scalar application and also gives `ComponentColumnRows` on the same split count.

Fix a local system, a common field for the parameters and segment models, packet coordinates and a one-block presentation of a co-tempered key. Assume the presentation condition, `PacketInput` at the ambient group, multiplicity freeness at both the ambient and residual keys, a splitting and the indicated nonarchimedean and countability hypotheses. In `ComponentIntegralRows` choose the block index and a component standard row for each inducing occurrence. Supply `ComponentExistenceInputs` there, including the embedding and uniqueness hypotheses of the highly non-tempered summand criterion. For each compatible inducing realization and each highly non-tempered summand, require scalar evidence and an integral model for every selection whose inclusion comes from that splitting. A generic choice of inclusion is unnecessary.

`ComponentIntegralModel` uses the following data.

* The six regular arrows in intermediate charts and admissibility at zero control the two composites. The upper rectangle and continued raw integrals use the same bottom family. The reflection uses the lift of the block flip, and the two multipliers use the inducing parameters.
* At zero a reordering family with convergence and regularity models the two reordering maps. Product charts express the two quotient maps and the block operator in a model of the auxiliary general linear block with `BlockImage` and `ReflectionIdentity`.
* The selected standard module embeds in the sorted induction, with nonzero composite down the left column. A faithful view of sections gives the selected tensor subspace and the two parity rules for the middle action.

The conclusion tests all highly non-tempered summands with a single inducing realization for each occurrence. It also provides a scalar comparison and a regular column for one such summand per occurrence. Existence of the analytic and representation models and the `ComponentScalarEvidence` comparison, including the Artin order identity in its general branch, remain hypotheses.

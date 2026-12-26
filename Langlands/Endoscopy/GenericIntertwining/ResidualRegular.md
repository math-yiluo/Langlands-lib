# Comparing normalized values by residual translation

The exceptional formula of AGIKMS v3, Theorem 1.8.1(1), motivates comparing two independently presented same-Levi families. The general regularity argument below compares translated normalized operators at zero. Its counted specialization uses `ResidualMass` inside one connected reductive rational-point model.

In `exceptional_of_integrals` the field `C.level.reductive` of the compact model requires `IsConnectedReductive G`. The two lifts and the conjugator all belong to that one group of rational points. In the full even orthogonal case the original lift and \(\epsilon\) have determinant minus one. Their residual product lies in the special orthogonal group, where the connected reduction of §2.3 is relevant. The full group is disconnected and the special group omits those two elements. The counted specialization therefore provides an intermediate comparison only. Applying the residual calculation in that case requires a separate transfer between the induced models for the two groups.

`Lift.RegularScaling` records the analytic correction, analyticity at zero of each scalar test of the relevant same-Levi operator on flat inputs, and agreement of the normalized operator with a specified multiple of the unnormalized integral on the punctured regular locus. The last property is eventual at zero. `NormalizingData.regularScaling` extracts these inputs without using the Jacquet continuations. By `normalizedRegularity`, scalar tests of the normalized Weyl operator are analytic at zero.

`Conjugator.normalized_at_zero` uses a flat extension of an arbitrary input vector. Translation gives a flat input on the conjugate model because the representative belongs to the compact subgroup. At common regular parameters approaching zero, equality of the ratios and the translation identity for the unnormalized operators give equality on all scalar tests. Uniqueness of limits gives equality of the tests at zero. The algebraic dual separates vectors, hence the normalized maps agree after translation. The proof requires neither regularity of the unnormalized integrals at zero nor division by a value of a correction at zero.

`CompactModel.IntegralFamily.normalized_eq_translate` derives the unnormalized identity from an accumulating overlap of the original integral regions, matching source cocharacters and the compact representative condition. It allows a pointwise equality identifying the second inducing family with the conjugate of the first. The two corrections can be specified separately.

For `PositiveStep.Specialization.exceptional_of_integrals`, write \(u\) for the original self-lift, \(\epsilon\) for the initial translation and \(b=u\epsilon^{-1}\). The maximal chain for \(b\) and the original integral family are both required to converge eventually along the natural parameters, with open initial regions. Their intersection therefore supplies the first overlap. The residual presentation is regular eventually in a punctured neighborhood of zero. Original regular points accumulating there and the local factor equalities of `original_equation` give the second overlap, with equal inverse Arthur scalars. Applying the preceding operator comparison and transporting the residual triple through the trivial twist and the action identification gives

\[
  (\epsilon.\mathrm{target}\,\Omega')
  \bigl(u.\mathrm{normalizedOperator}(\pi_0,R_0,\kappa(0)) f\bigr)
  =\Omega(L(\epsilon)f).
\]

Here \(R\) and \(\kappa\) are the original family's data, while \(\Omega,\Omega'\) are the residual functionals after reindexing. This application replaces the conjugation square at zero by regular scaling for the two families, their initial convergence, the indicated geometric identifications and scalar comparisons. It retains the residual maximal chain, the Jacquet continuation and the local factor hypotheses.

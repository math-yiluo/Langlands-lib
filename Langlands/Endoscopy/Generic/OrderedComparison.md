# Connected comparison from ordered orbital tests

`Langlands.Endoscopy.Generic.OrderedComparisonStatement` gives a sufficient
condition for `ClassicalPacket.Comparison` at one endoscopic split. It
connects the tests of [`TensorTests`](../Tempered/OrderedCriterionStatement.md)
to the regular coefficient calculation in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.3,
pp. 184–185, with averaging as in Remark 1.6.2, pp. 22–23.

Fix coordinates on the three connected groups, germ models $A,B,B'$,
and an external tensor expansion $T$ for the two factors. The matching
relation in the tests uses the given endoscopic embedding and extensions
of the connected tests to the full groups. Assume `ProjectedRows` for
this relation, so that the group orbital equations have the two
covariances needed for independent averaging on the factors.

The hypotheses include the orbital realization for $A$, `AtOrbit` for
its distinguished orbit and for every regular orbit of each factor,
invariant fibres and symmetries for the three models, and the Kottwitz
identities for the given Weil data. The distinguished value of $\Delta$
must equal the normalized nilpotent factor. The orbital tests use this
same $\Delta$, the model charts and the Fourier measures of $A$ and $T$.
Under these hypotheses the comparison exists. The conclusion concerns
one split and assumes the stated orbit, representation and transfer inputs.

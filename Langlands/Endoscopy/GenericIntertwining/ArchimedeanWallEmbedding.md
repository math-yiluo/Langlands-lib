# Embeddings into a refinement

This is a step in comparing the two unnormalized integrals of AGIKMS, Appendix A.6, p. 151, with integrals for finer parabolics. It combines [`InducingMap.sectionLift`](ArchimedeanInducingLift.md) and the continuity criterion of [`InducingMap.continuous_read`](ArchimedeanDetection.md) with the fixed pictures of [scalar descent](ArchimedeanWallDescent.md).

Let $j$ inject the smooth inducing vectors into a smooth induction on the zero Levi, with evaluation at the identity continuous in the smooth vector topology. At $g$ the new section has value $j(F(g))(1)$, identified with the chosen coefficient space by an equivariant continuous linear equivalence $E$. The parameter is the sum in the inner and outer split coordinates. `InducingMap.picture` allows an equivalent description of this parameter by equality.

The section lift is injective because its restriction to every translated zero Levi recovers the entire inner section $j(F(g))$. Coefficient transport preserves injectivity. The map commutes with compact translations by evaluation, hence preserves compact-finite vectors. `picture_flat` compares the lifts for two outer parameters with the same inner parameter. Restriction to the maximal compact determines the output, and the change of picture leaves these input values fixed.

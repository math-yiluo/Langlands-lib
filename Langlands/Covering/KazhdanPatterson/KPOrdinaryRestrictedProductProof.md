# Normalization of the product of ordinary operators

`kpOrdinaryRestrictedProduct` splits the restricted action with `exists_restrictedTest_split_box`. The exceptional set for the measure can be empty because every integral subgroup has mass one. This gives a single $c>0$ satisfying `KPOrdinaryHaarScale` and an operator identity with that same coefficient.

Define $L(g)$ by projecting to vectors fixed by the compact tail outside $V$ and then integrating the archimedean action against the pullback of $g$. The infinite action preserves this subspace, and each omitted spherical subgroup acts trivially there. At a displayed place the local group commutes with both the projection and the infinite action, hence also with $L(g)$.

The splitting formula uses group scheme coordinates and a list of global places. Change variables by the completion chart in the vectorwise integral at each place. The finite measures and the tests are transported together. The local operators at distinct places commute by integrating the commutation identities for their group actions twice. This permits reindexing the product by the elements of the subtype of $V$ in the order used by `kpAmbientTestProduct`.

Thus the restricted action is $c$ times the product $Y(f)L(g)$. Apply `kpOrdinaryRestrictedTrace` to this action. Scaling the discrete compression by $c^{-1}$ preserves trace class, and nonzero weight for the product gives nonzero weight for the restricted action. Homogeneity of the compressed trace then cancels $c$ from the formula for every contributing summand.

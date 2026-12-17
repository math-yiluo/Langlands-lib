# Restricting a twisted character to a component

`Langlands.Endoscopy.Tempered.CosetRestrictionStatement` is an internal character identity motivated by AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.6 pp. 22–23, §1.10 p. 30 and Remark D.2.2 p. 182. It concerns a single trace. Packet weights and indices enter separately.

Let $H$ be an open subgroup of a locally compact Hausdorff totally disconnected group $G$. Use Borel Haar measures with the measure of $H$ obtained by restriction. Take a complex representation $\pi$ admissible on $G$ and on restriction to $H$. For $r\in G$ the test `cosetTest H hH r f` has value $f(h)$ at $rh$ and vanishes off $rH$. The statement is that for any linear endomorphism $A$ the twisted distribution of $\pi$ with operator $A$ at this test equals that of $\pi|_H$ with operator $A\pi(r)$ at $f$.

Indeed left translation puts $\pi(r)$ to the left of the integrated action of $f$ on the restricted representation. Cyclicity of the finite-rank trace then puts it on the right of $A$. The identity makes sense without an equivariance condition on $A$.

For the full even orthogonal group and its special orthogonal subgroup, $r=1$ handles zero extension of a connected test as in Remark D.2.2. The other choice of component enters the residual ECR2 calculation when the residual dual element has negative determinant. Then with $A=1$ the inserted operator is $\pi(r)$. The formula keeps the whole restricted representation, so `BaseChange.twistedDistribution_eq_sum_diagonal` can be applied to a decomposition with more than one summand. No assertion about irreducibility on restriction or about a choice of generic extension is built into this identity.

# Restriction of analytic projective twists to a hyperplane

The morphism `complexProjectiveHyperplane c k` transports the graded-substitution embedding to the base-change model of complex projective space. It is a closed immersion over \(\operatorname{Spec}\mathbf C\). When \(c_k\ne 0\), it represents the hyperplane given by the coefficient vector \(c\). `ProjectiveHyperplaneAnalyticTwistStatement` gives an isomorphism between the pullback of the analytic line \(\mathcal O(d)\) and the analytic line \(\mathcal O(d)\) on the smaller projective space, for every integer \(d\). The restriction isomorphism only needs the graded surjection, which also exists when \(c_k=0\).

The proof uses the pullback comparison for twists along Proj of a graded surjection from a ring generated in degree one. The polynomial and base-change models carry the same algebraic twists, using the comparison of the two models and the identification of tensor powers of \(\mathcal O(1)\) with twists. Commuting analytification with module pullback gives the analytic isomorphism.

This is the twist restriction used in the hyperplane induction in [Serre, *Géométrie algébrique et géométrie analytique*, no. 16, Lemma 8](https://www.numdam.org/item/AIF_1956__6__1_0/).

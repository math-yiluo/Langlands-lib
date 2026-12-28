# A quotient retaining selected Jacquet multiplicities

`InitialProjectionStatement` is a finite-length reduction for the ordered induction in the reconstruction of the standard module. Its application is motivated by AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. The selection argument is internal to the passage from composition multiplicities to the quotient used by `JacquetProjection.Data`.

Let $X$ be a finite-length smooth complex representation of a group with a topology. Select any collection of isomorphism classes of irreducibles by a predicate $P$. Assume `InitialProjection.Detects` for $X,P$. This means that whenever a subrepresentation of $X$ has a selected irreducible subquotient, it admits a selected irreducible quotient. The two irreducibles may be different. Then $X$ surjects onto a finite-length representation $Q$ whose composition factors, counted with multiplicities, are exactly those of $X$ selected by $P$. The conclusion includes the case of an empty selection. No splitting is claimed.

In the second assertion take the normalized Jacquet module $J$ of the model of an irreducible label $\pi$ of a nonarchimedean local group. Use a semidirect decomposition $P=M U$ with $U$ closed and the `IsUnimodularModulus` hypothesis of the normalized adjunction. Assume finite length of $J$ and detection on its subrepresentations for a predicate on irreducible $M$-classes. Let `word` be a finitely supported natural multiplicity vector on any set of labels, and `read` a natural-linear map from such vectors to the integral lattice of irreducible $M$-classes. Suppose that

* `read word` equals the selected part of the full composition vector of $J$,
* `read` sends the unit vector at $z$ to the class of a specified irreducible $\tau$ of $M$, and
* the normalized induction of $\tau$ is equivalent to the given smooth representation $D$.

Then `JacquetProjection.Data π word z D` is inhabited. The detection and multiplicity hypotheses are separate from the calculation of the actual quotient. This construction imposes no singleton support condition on `word`.

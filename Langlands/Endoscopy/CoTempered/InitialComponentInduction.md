# Induction counts on a fixed parabolic of an index-two group

`InitialComponentInductionStatement` is a derived step toward the induction comparison in `InitialRoute.Compared`. Its motivation is the passage to Aubert dual labels in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3, printed pp. 122–129. The formulation uses the rational charts and extension systems of `RationalInductionLabels`.

Take a local group $L$ with an index-two open subgroup realized by a connected rational chart over a nonarchimedean local field. Fix matched terminal data, center ranks, a root indexing and the corresponding ambient extension system $I$. Write $D_I$ for its duality on labels. Let $R,Q$ be full parabolic decompositions with common Levi $M$ and opposite restrictions in the chart. The full parabolics are closed with compact left quotients and continuous Levi projections. The statement includes local compactness of $M$, the nonarchimedean group instances and regularity of the ambient Haar measure.

For two smooth Levi representations $X,Y$, `Position` requires $X$ to represent an admissible irreducible label and $Y$ its specified dual. It distinguishes two cases.

* If $M$ lies in the distinguished subgroup, use the connected rational duality of the Levi. The `Generic` condition concerns $Y$.
* If $M$ contains the chosen outside involution, use matched terminal data and an extension system for the full Levi, with center ranks computed using the exterior roots. The `Generic` condition concerns $X$.

`Generic` asks for a family of continuous positive norm characters such that the two normalized inductions of the indicated Levi representation become isomorphic for a dense set of unramified twists. It leaves open whether the trivial twist belongs to this set.

Under these assumptions, for every ambient admissible irreducible label $\pi$ and natural $n$,

$$[i_R X : \pi]=n \quad\Longleftrightarrow\quad [i_R Y : D_I\pi]=n.$$

These are actual Jordan–Hölder multiplicities. The statement leaves the construction of the chart, the coefficient identifications, and generic isomorphisms for particular table entries as inputs.

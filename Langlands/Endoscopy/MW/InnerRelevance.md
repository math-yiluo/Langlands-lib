# Relevance for a quasi-split group with inner twist

`InnerRelevanceStatement` expresses the lemma of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.9, p. 13, in
the contracted-product model. Let $G$ be quasi-split over a field $F$ of
characteristic zero and assume the twist is inner over $\overline F$.
Take a geometric norm chart to a connected reductive group $H$ with Weyl
compatibility and a Galois square for each automorphism of $\overline F/F$.
Use the induced space $S$ with map of centers given by restriction of the
torus map. These are the chart properties in `MatrixCorrespondenceStatement`.

For $\delta\in S(F)$ the following conditions are equivalent.

* The geometric class attached to $\delta$ contains a strongly regular
  source point (`SpaceNorm.StrongTarget`).
* There is a rational source point $p$ with $(\delta,p)\in D$, the
  strongly regular rational matching relation of `RationalDiagram`.

Moreover $D$ is nonempty if and only if $S(F)$ is nonempty. Thus in this
case existence of a rational target point suffices for relevance, and every
relatively strongly regular rational target has a rational match. The
statement uses the small universe of the Weyl realization theorem.

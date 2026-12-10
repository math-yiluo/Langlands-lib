# Coherent analytic quotients on complex projective space

`projectiveSpaceAnalyticCoherentQuotient` proves
`ProjectiveSpaceAnalyticCoherentQuotientStatement` by applying
`projectiveSpaceAnalyticCoherentQuotient_of_analyticInputs` to
`projectiveSpaceAnalyticCohomologyFiniteAllDegrees`,
`projectiveSpaceHolomorphicStructureCoherent`, and `closedImmersionVanishingGerms`.

The stalk-generation proof follows Serre's induction on projective dimension.
Multiplication by a hyperplane equation has kernel and cokernel supported on the
hyperplane. Eventual vanishing for the twists of these modules and finiteness of
first cohomology give surjectivity on global sections of the cokernel projections
for sufficiently large twists. At a point of the hyperplane, the lifted sections
generate by Nakayama's lemma. [Serre, *Géométrie algébrique et géométrie analytique*, Lemma 8](https://www.numdam.org/item/AIF_1956__6__1_0/).

Untwisting at each point gives generating maps from analytifications of finite
sums of algebraic twisting lines. Compactness gives a finite family of these maps
covering every point. Their sum is the required epimorphism from the analytification
of a finite locally free algebraic module. [Serre, *Géométrie algébrique et géométrie analytique*, no. 17](https://www.numdam.org/item/AIF_1956__6__1_0/).

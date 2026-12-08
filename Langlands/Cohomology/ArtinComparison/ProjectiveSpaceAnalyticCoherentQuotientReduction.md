# From generation at stalks to a finite locally free algebraic source

`ProjectiveSpaceAnalyticCoherentQuotientReductionStatement` is the implication from
`ProjectiveSpaceAnalyticStalkGenerationStatement` to
`ProjectiveSpaceAnalyticCoherentQuotientStatement`. The hypothesis gives one surjective
stalk map at every point from the analytification of a finite sum of copies of an algebraic
twist. The conclusion gives a sheaf epimorphism from the analytification of a finite
locally free algebraic module. The theorem `projectiveSpaceAnalyticCoherentQuotientReduction`
proves this implication.

For each chosen morphism, the locus of surjectivity of its stalk maps is the complement of
the support of its cokernel, since stalks preserve cokernels. The cokernel has finite type
as a quotient of the coherent target, hence has closed support. The resulting open loci cover
the complex point space, and compactness supplies a finite subcover. The isomorphism
`Stacks.ProjectiveCohomology.projModelIso` over the base identifies relative projective space
with polynomial Proj, to which `compactSpace_schemePointTopology_of_isHProjective` applies.

Each chosen twist is algebraically invertible, hence finite locally free of rank one. On the
intersection of finitely many local trivializing opens, a finite coproduct of finite locally
free modules is free on the disjoint union of the finite local bases. Thus the finite direct
sum of the algebraic sources is finite locally free. Analytification preserves the coproduct
as an inverse image of modules, so the chosen morphisms induce a morphism from its
analytification. At every point the map on stalks factors the surjective map from one
summand in the finite subcover. Stalkwise surjectivity gives the required epimorphism.

The argument uses the compactness step in Serre's GAGA, n° 16–17. It allows different
twists on the finitely many summands, which suffices for a finite locally free source.

## Source

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
n° 16, p. 25, and n° 17, p. 27 (PDF pp. 26 and 28). Literature ID `serre-1956-gaga`,
SHA-256 `9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`.

# Fixed-level reduction of rational Hecke structures

The fixed-level occurrence argument of
[`SimilitudeAutomorphicCharacterOccurrence`](SimilitudeAutomorphicCharacterOccurrence.md)
applies to a complex finite factor. The coefficient representation can still be defined over
a smaller field. This gives the algebraic step from compact automorphic cohomology to the
rational Hecke structure in
[`SimilitudeCohomologicalHeckeRationalityStatement`](SimilitudeCohomologicalHeckeRationalityStatement.md).

`exists_nontrivial_complexAutomorphicCharacterHeckeHom_of_invariantComplements` uses the
central character of the irreducible archimedean module to factor the automorphic embedding
through its character space. Evaluation at a nonzero fixed vector embeds the archimedean
module into the fixed-level character space. An invariant complement to this image gives
a retraction by projection and the inverse of evaluation onto its image. The retraction
persists after tensoring by the inverse-character coefficient space and taking relative
cohomology. Inclusion of the inverse-character coefficient space induces a surjection
onto full-coefficient relative cohomology. A nonzero class lifts to a nonzero class with
inverse-character coefficients, which gives a nonzero Hecke map by the split evaluation
lemma.

`SimilitudeCohomologicalHeckeRationalityReductionStatement` assumes invariant complements
and an injective comparison for each character at a given compact open level. The comparison
intertwines the double-coset operators with scalar extensions of operators on a
finite-dimensional space over the coefficient field.

In the proof `exists_rationalHeckeEmbedding_of_automorphicLevelComparison`, the nonzero
fixed vectors of a smooth
irreducible representation form a simple module over the level Hecke algebra. Thus the
occurrence map has zero kernel, and its composition with the comparison gives the
embedding. The cohomology Hecke action comes from a complex algebra homomorphism, so
restricting scalars along the coefficient map gives a complex-linear map. When the fixed
vectors vanish, the zero model suffices.

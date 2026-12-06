# The trace sums for determinant twists of cuspidal presentations

`CyclicInductionFibrePresentationTwistStatement` applies the local determinant
twist of Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)* (1995), Proposition 4.5(b), to the two sums of
traces of cuspidal presentations in the situation of §8.10. Given the
common-sum identity at the distinguished place for one pair of families,
the theorem gives it for their actual twists by a Hecke character downstairs
and its idelic norm pullback upstairs, using the same coefficients and Haar
measures. In particular, the norm pullback of a global norm power is the
global norm power on the extension field, by `full_ideleNorm`.

The proof uses the algebra isomorphism from the completed tensor product to
the single upper completion. The defining square of scalar embeddings
commutes, so the determinant norm commutes with the two coordinate
isomorphisms. Together with `HeckeCharacter.normComp_finiteComponent`, this
identifies the upper local twisting character with the norm pullback of the
lower local character. The local equivalences of the twisted presentations
identify their components with the algebraic determinant twists in those
coordinates. The compensated twist identity gives the two sums on these
algebraic twists. Ordinary character invariance and conjugation of the lower
intertwiners through the local equivalences carry both sums to the twisted
presentations.

# The common centralizer in the prescribed spherical ranks

`restrictionEmbeddingAtRank` reads the restriction of scalars in the
target rank supplied by the spherical Hecke algebra. Its regularity
condition and the triviality of the determinant weight on the common
centralizer agree with those of the original restriction embedding.
`restrictionCentralizerAtRankContinuousMulEquiv` supplies the common
centralizer with its actual topology in those coordinates.

`KappaMatchAtRank` is the weighted matching relation written in the
supplied indices of the ambient group. `kappaMatchAtRank_iff` identifies
it with `KappaMatchAt` after the ambient measure is pushed forward and
the test is pulled through the inverse rank reindexing. Equality
elimination on the target rank reduces these statements to reindexing
by the identity and the corresponding comparisons for restriction of
scalars. The two field universes are independent.

The compatibility and common-centralizer requirements are those of
Henniart–Herb, *Automorphic induction for GL(n)* (1995), §3.6, p. 141.
The rank reindexing expresses the same local setup in the spherical
coordinates for the two-block descent of Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires* (1991), VIII.5, pp. 894–895.

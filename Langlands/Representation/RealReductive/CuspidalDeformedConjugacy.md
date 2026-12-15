# Common irreducible sources after imaginary deformation

`deformedConjugacyEquiv` chooses a continuous intertwining equivalence of the
normalized inductions at imaginary deformations of two exponents when the
original opposite Langlands data are compact-conjugate. The conjugator matches
the original positive systems because it matches the opposite ones and acts
linearly on roots. It thus matches the parabolic subalgebras, each the sum of
the zero root space and the positive root spaces. Conjugation matches their
normalizers as well. The parameter equality passes to the imaginary deformation
pointwise, so `inductionConjugation` supplies the equivalence.

For connected real points, `CuspidalInductionSummands.deformed_common_source`
starts with an irreducible Hilbert representation admitting injective continuous
intertwiners into two outer summands. By `outer_conjugacy` their opposite
Langlands data are compact-conjugate. At each natural number $t$, one of the
deformed outer inductions splits by `temperedInductionDecomposition`. The
coefficient is nonzero and so is the induced space, hence there is at least one
irreducible summand. Its embedding and the equivalence above provide embeddings
into both deformed outer inductions. Composing with `deformed_embedding` yields
a common irreducible source for the two full principal series at $t$. This
source can depend on $t$.

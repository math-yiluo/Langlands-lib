# Ordinary parabolic coinvariants in stages

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV, Lemma 3.4,
printed pp. 82–83, compares exponents of a minimal parabolic with the
exponents of the inducing representation in a standard Levi. The
underlying quotient comparison takes ordinary nilradical coinvariants in
stages.

For a standard face, `ParabolicPair.StandardFace.nilradical_sup_zeroLevi`
splits the positive restricted root spaces of the minimal parabolic
according to their values on the larger parabolic's regular element.
Strictly positive values give the larger parabolic's nilradical via the
positive adjoint eigenspaces. The vanishing positive roots lift from
those of the minimal parabolic in the zero Levi, with the same root
spaces in the ambient algebra.

`GKModule.parabolicCoinvariantsInStages` then factors the minimal
coinvariant projection through the larger parabolic's coinvariants. Its
kernel is spanned by the images of the zero Levi minimal nilradical
acting on that quotient. The proof uses real nilradical directions to
span the same complex images as the complexified nilradical. The
nilradical sum expresses each minimal generator as the sum of a generator
killed by the first quotient and a zero Levi generator. Each zero Levi
generator also comes from the minimal nilradical, giving the reverse
inclusion.

# Regular character formula data for associated Levis

The induced character formula of Henniart–Lemaire, II.4.5 (3), sums over a
Levi class system in the regular semisimple norm class. The weight comes
from the determinant on the ambient Lie algebra modulo the Levi Lie
algebra. This module proves the algebraic comparisons of these data under
permutation conjugation.

`IsLeviClassSystem.leviConjugation` keeps the index set of the class system.
Multiplying an ambient conjugator by the inverse Weyl representative
places the same ambient element in the associated Levi. The Levi
conjugation equivalence transfers the conditions of completeness and no
repetition.

`relativeParabolicDiscriminant_leviConjugation` uses the equivalence of the
block partitions to reindex the block-diagonal Lie submodule. The resulting
quotient equivalence intertwines the adjoint actions. Conjugacy of the
endomorphisms gives equality of the determinants.

`exactNorm_leviConjugation` transports a twisted conjugator and the equality
of exact block norms. The permutation matrix is entrywise fixed by σ,
and scalar extension preserves it. The cyclic norm of the conjugated
ambient element therefore equals the scalar extension of the conjugated
ordinary element. Injectivity of the block-diagonal embedding recovers all
the block norm identities.

The comparisons concern the data of the character formula. The
associated-induction identity used in Rogawski's proof of Lemma 8.2 requires a
comparison of the characters and their distributions.

# Cardinality of a common weak base change fibre

`Langlands.Automorphic.Unramified.cyclicCuspidalFiberCardinality` proves
`Langlands.Automorphic.Unramified.CyclicCuspidalFiberCardinalityStatement`.
It takes the cyclic cuspidal fibre theorem, a cyclic Galois extension
of number fields `E/F`, and an injectively indexed family of cuspidal
classes over `F` with genuine spectral attachments. Suppose the same
spectral system over `E` is an arithmetic weak base change of each
attachment. The index set embeds into `Fin [E : F]`.

For a nonempty family, fix one class and use the fibre theorem to express
each other class as a determinant twist of it by a norm-trivial Hecke
character. The norm-kernel character theorem gives a fixed generator `η`
and represents each norm-trivial character by `η ^ k` for some
`k < [E : F]`. Choose such an exponent for each index. If two exponents
are equal, `IsFiniteOrderDeterminantTwist.target_unique` identifies the two
classes, and the indexing hypothesis identifies their indices. The empty
family gives the empty embedding.

This is the bound on the number of terms in Arthur–Clozel (1989),
Chapter 1, §6.3(b), immediately after (6.5), printed p. 57. It follows
from the description of two lower spectra with equal residue-degree
powers in Chapter 3, Theorem 3.1, printed p. 201, and the norm-kernel
character used there.

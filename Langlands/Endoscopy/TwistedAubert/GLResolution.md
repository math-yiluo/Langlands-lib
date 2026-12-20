# The signed GL complex through the support degree

`GLComplex` collects the finite-length input, the twist and the compatible
signed action on the actual GL cut complex. `pinned` uses `glChain` to supply
the compatibilities for the pinned twist and an intertwining isomorphism on
the input. Each degree has finite length by `degree_hasFiniteLength`, hence
is admissible by `glFiniteLengthAdmissibility`. The equivariance and
differential identities in `ActionLaws` give `equivariant` and the
commutation in `traceDiagram`.

`Supported B` requires the input to be a subquotient of normalized induction
from a finite-length quasicuspidal representation of the Levi of block shape
`B`. Under this hypothesis `concentrated` follows the associated-Levi
Jacquet argument in `Langlands.Representation.Aubert.SignedEffectivityProof`,
retaining exactness of the complex itself. For positive rank the support gives
a bound on the number of Jacquet blocks. This bound passes to associated Levi
subgroups, which have equal block counts. The graded support quotient results
give injectivity at the start and exactness below the support degree.
The bound also forces the higher terms to vanish. Reflection of concentration
from the associated Jacquet complexes gives the assertion for the original
complex. For rank zero the block count is zero and the degree bound suffices.

Consequently `exactBelow` holds through the degrees strictly below
`B.length - 1`, and `vanishes` gives zero degree spaces strictly above it.
These facts isolate the last quotient in the signed trace calculation for
AGIKMS §4.1. Its identification with a prescribed irreducible representation
and the normalization of its operator are separate assertions.

# Gluing in étale frames

For an étale right torsor, `GradeDescent.framed` is the sieve of arrows whose
source admits a section of the torsor. Pulling back the torsor and taking an
étale trivializing family shows that this sieve covers each test.

A `Formula` specifies a point of a scheme over the base on every framed test
mapping to a fixed test. It commutes with restriction and is invariant under
constant frame changes. Following the gluing argument of `EtaleTwistMapProof`,
`Formula.independent` first writes the change between two frames as a locally
constant function, then restricts to its open fibers. The formula is therefore
independent of the frame, and its values constitute a matching family on the
sieve. Subcanonicity gives `Formula.existsUnique`. In particular `framed_ext`
allows comparison of morphisms after restriction to all framed tests.

The auxiliary `Model` transports gluing and comparison to any coordinates for
the represented functor. This version lets one work with matrices and columns
throughout a change-of-basis calculation.

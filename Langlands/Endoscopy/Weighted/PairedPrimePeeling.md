# Paired comparison from splitting over large fields

This is a reduction of the local comparison to splitting and arithmetic
hypotheses. Its finite splitting step uses the pattern of Halleck-Dubé,
§17.3, Lemmas 17.17–17.18. The descent through prime-power extensions is
a separate argument using `PrimeDescent`.

`PairedInterval.Splitting` fixes an invariant frame, a system of Levi spaces
with the prescribed first fixed flats, and adapted cuts on the two sides of
a paired interval. The paired weight-space theorem identifies the second
fixed flats with these same spaces in the transported frame. The realization
in the rational quotient supplies the complement condition for nonzero
splitting coefficients. Thus the two splitting formulas can use the identity
isometry of the common Euclidean space.

`Splitting.Peels x y` asks for ordinary rows on sets of places and a partition
into a retained and a removed block. It requires ordinary splitting on the
admitted faces, stable comparison on both the whole set and the removed
block at every intermediate Levi pair, and nonvanishing of the first bottom
stable value on the removed block. The retained ordinary rows on the reachable
subsystems must be $x,y$. By `PairedInterval.local_of_peeling` this implies
the fixed-coroot comparison between their top stable values.

`PairedAt.of_prime_peeling` supposes such partitions exist for all sufficiently
large prime indices, with retained rows descending individually to the
positive-normalized ordinary rows of the two local systems. Prime descent
commutes with the two stable recursions and with multiplication by the
constant coefficient. The resulting sequences agree at all sufficiently
large primes, so uniqueness gives the equality on positive-normalized
stable values. The paired Haar condition and lattice compatibility remove
the common positive factor by `PairedAt.positive_iff`.

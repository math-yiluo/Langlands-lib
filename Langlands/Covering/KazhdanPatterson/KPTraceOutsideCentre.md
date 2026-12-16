# Centre conditions for the outside units

`OutsideCentre` asks an adelic covering character to be trivial on the
central part of each local lifted level at the finite places outside a
specified finite set. Triviality on the full product level away from a set
of places with the same or fewer finite exceptions suffices, by applying
the condition to single-place embeddings. `exists_outsideCentre` therefore
gives this condition for any continuous central character after a finite
enlargement of the set, using `exists_finset_trivialOnLiftedCentre`.

On the linear side `linear_unramified` proves triviality on the integral
centre from a nonzero fixed vector at the given place. The proof writes a
central matrix as a scalar and uses `adicComparison` to transport the
integrality of the matrix and its inverse. The action of the resulting
scalar on the fixed vector is also given by the idele character. Cancellation
of the vector gives the result.

`RealizesTensor.tameOutside` combines these facts with the two finite
restriction identities of a tensor realization. If the prescribed set
satisfies `OutsideCentre`, the cuspidal realization has spherical vectors
outside it, and $n$ is a unit there, the scaled unit factors satisfy
`TameOutside` away from that set and the infinite places. For the covering
condition the proof transports a central element through the twisted local
equivalence and applies the restriction identity. This isolates the
ramification issue in using the outside units for Flicker–Kazhdan §20.
Finite enlargement alone gives no assertion about the covering character
at the added places.

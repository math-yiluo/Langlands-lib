# The two genuine exceptional constituents in rank two

`IsRankTwoExceptionalSequence hn P Q S L` combines the head, socle and
Jacquet conditions of `IsRankTwoExceptionalSocle hn P Q L` with an
irreducible socle $S$ of the induction $I(P)$ and a short exact sequence
$$0 \longrightarrow S \longrightarrow I(P) \longrightarrow L \longrightarrow 0.$$
The maps are actual intertwiners. In the application to the decreasing
half-power parameters in `rankTwo_exceptional_head`, $Q$ is the reversed
datum, so $L$ is also the irreducible socle of $I(Q)$.

`IsRankTwoExceptionalSocle.not_irreducible` rules out irreducibility of
$I(P)$. If it were irreducible, the projection onto $L$ would be an
isomorphism. Its normalized Borel Jacquet module would then be isomorphic
to the torus representation of $Q$, which has length one by irreducibility.
This contradicts `rankTwo_jacquet_length`.

`IsRankTwoExceptionalSocle.exists_sequence` now takes the kernel of the
projection and equips it with the genuine action inherited from $I(P)$.
By `rankTwo_simple_proper_factors` and `HasSimpleProperFactors.socle_ker`
this kernel is the irreducible socle. The inclusion and projection give
exactness directly from the definition of the kernel.

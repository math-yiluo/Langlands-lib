# Generic purity from a mixed filtration

`genericLissePurity` proves `GenericLissePurityStatement`. It gives
the filtration argument for the local system step in the proof of
Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Corollary 5.3.4,
p. 136, with an explicit upper bound on the weight.

Fix the embedding $\iota$ and weight bound $w$. By
`isMixedOfWeightsAtMost_iff_filtrationClosure`, a mixed Weil sheaf of
weights at most $w$ has a finite filtration with punctually pure
quotients of weights at most $w$. Induct on this filtration. The
inductive claim gives a dense open on which every further open
restriction isomorphic to an irreducible lisse sheaf has the required
purity. For the zero sheaf take the entire scheme, since each restriction
is zero and an irreducible lisse sheaf is nonzero.

For a step $0\to A\to B\to Q\to 0$, intersect the dense open supplied
by induction for $A$ with a dense open on which $A$ is lisse. The latter
exists by `exists_dense_isLisse_upperStar` since the scheme is reduced
and of finite type over the finite field. The intersection is dense and
open. On any smaller open $V$, the restriction $A|_V$ remains lisse.

Given an isomorphism $B|_V\simeq L$ with $L$ irreducible lisse,
exactness of restriction gives a monomorphism $A|_V\to L$. If it is
invertible, apply the induction hypothesis to this isomorphism. Otherwise
irreducibility forces $A|_V=0$. Exactness then gives a monomorphism
$L\to Q|_V$. The quotient $Q$ is punctually pure of some real weight
$v\leq w$. Pullback to $V$ and passage to the subobject $L$ preserve
this weight by `IsPunctuallyPureOfWeight.upperStar` and
`IsPunctuallyPureOfWeight.of_mono`. The dense open is chosen independently
of $V$ and $L$, while the weight can depend on the restriction.

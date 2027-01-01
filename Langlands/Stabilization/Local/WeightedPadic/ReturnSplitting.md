# Splitting the returns on a fixed space

`ReturnSplittingStatement` asks for a common decomposition of the base fixed space for the standard pairs in `RationalChambers.HasStandardPairs`. It is an internal step toward the summands of `ChamberClearingStatement`. The source of the scalarity is the action of a return after applying an intertwiner of the inducing representation into an irreducible representation, as in `StandardReturnProof`.

Fix rational twisted chambers in characteristic zero, a full height lattice, a tempered inducing representation and full standard pairs at a common level on $S$. Write $J_P(s)$ and $J'_P(s)$ for the forward and opposite operators at zero shift. There should be finitely many nonzero idempotents $T_i$ summing to the identity, with $T_i T_j=0$ for $i\ne j$. No self-adjointness is required. The empty sum is allowed for a zero space.

Each $T_i$ must commute with every $J'_P(s)J_P(t)$ for $s,t\in S$. For each $P$ there must be a continuous nowhere vanishing scalar $b_{i,P}$ on $S$ with

$$
J'_P(s)J_P(s)T_i=b_{i,P}(s)T_i .
$$

Thus a mixed product preserves the summand even when the two twists differ. This leaves the bounds and Laurent factorizations of normalized operators to be proved separately.

# Proof of the trace equations and orbital subtraction

`geometricTrace` proves `GeometricTraceStatement` following the definitions at the start of §10 and the subtraction of (7.6) on p. 132 of James Arthur, *A stable trace formula I. General expansions*.

Write $P$ for the proper sum of pullbacks and $P_{\rm orb}$ for the sum of proper orbital distributions. In the quasi-split case the definition $S^G=I-P$ gives $P+S^G=I$. Conversely, the normalization forces $I^{\mathcal E}=I$ and subtraction forces $S^G=I-P$. In the other case $I^{\mathcal E}=P$ and the family indexed by proofs of quasi-splitness has empty domain. This proves uniqueness of both maps.

The kernel of the quotient map is the stably null subspace, so the pullback of each auxiliary form vanishes on this subspace. Evaluate the finite sum of linear maps term by term and replace the image of the test under transfer by the class of its matching representative.

Expanding the definitions in (10.6) gives $P(f)-P_{\rm orb}(f)$ in both cases. In the quasi-split case the invariant trace terms cancel against the two residual terms. Use `properExpansion` to evaluate $P_{\rm orb}(f)$ on the same matched family. The elliptic representatives form a finite type, so subtraction distributes over the sum and gives the asserted auxiliary differences.

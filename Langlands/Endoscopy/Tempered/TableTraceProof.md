# Expanding finite-rank traces on the local carriers

The theorem `tableTrace` proves `TableTraceStatement`. First `OccurrenceAction.trace_eq` applies the resolution of the identity to the image of $T=R A(f)$, giving $T=\sum_j i_j p_j T$. Take traces and cycle the finite-rank map $p_j T$ past $i_j$ using `FiniteRankEnd.trace_comp_of_hasNoetherianRange`. The resulting operator on the occurrence space is

$$
  p_j R A(f) i_j = p_j R i_j I_j(f)=w_j D_j I_j(f).
$$

Cycle the finite-rank integrated action past $D_j$ and take the weight outside the trace. This puts the product in the order defining `BaseChange.twistedDistribution`.

For the induced family the common weight comes out of the sum, giving the required table operator on the averaged zero extension. For each connected factor `factorTrace` expands `connectedValue` and distributes its inverse index over the sum. The resulting terms agree occurrence by occurrence since the endomorphisms are identities. Substitution in the stable product formula and the given preservation of matching completes the two test maps.

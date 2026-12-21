# Local constancy of the stable orbital sums

`stableLocal` proves `StableLocalStatement` from `RegularDetection` in the setting of MW I.4.11(i). Fix a test $f$ on the auxiliary group $J(F)$, with the prescribed central transformation law and support over a compact subset of $H(F)$. Under the coherence, torus measure and convergence hypotheses of that statement, its stable orbital sum is locally constant on the strongly regular auxiliary locus. The sum uses one representative of each rational class in the stable class, with the given normalization by the projected discriminant.

## A single normalized integral

Work on the slice through a regular point $p$ consisting of regular $q$ for which $qp^{-1}$ is in the twisted stabilizer of $p$. By `StableTransport` the geometric stabilizers coincide. By `StableIntegrand` the neutral subgroups determining the quotient integrals downstairs also coincide. The identity between them preserves the chosen Haar measures by `Stable.TorusMeasures` applied to geometric conjugation by $1$. The quotient integration theorem `conjugateMeasure` at $1$ therefore identifies the quotient measures by the map induced by the identity on representatives.

The integrands agree on all representatives when $q$ is sufficiently close to $p$ on this slice. The uniformity comes from `MatrixRecovery` and `StableCompact`, which recover a compact bound for the projected orbit of $p$ from the support bound at $q$. This allows `StableIntegrand` to use properness at $p$ and compactness to obtain a single neighborhood for all conjugators. The normalization is constant there after further shrinking, by `StableDiscriminant`. Changing variables under the quotient identification now gives `normalized_near`.

## The stable sum

For rational conjugate points, `Stable.normalized_translate` with central multiplier $1$ and the coherence hypothesis gives equality of normalized integrals. Applying `RegularSlice.sum_near` from `StableTransport` to this invariant function gives constancy of the sum along the slice. It uses finitely many simultaneous neighborhoods and a bijection of rational classes obtained by transporting geometric conjugators.

Finally `RegularSlice.near` from `RegularSlice` shows that every sufficiently close regular point is rationally conjugate to a point of the chosen small slice. That point is regular by geometric transport of regularity. The comparison `StableRepresentatives.sum_translate` at $1$ equates the sums for the two transversals. This proves `sum_locallyConstant`. Evaluating the finite sum of normalized linear forms at $f$ gives exactly the asserted local constancy.

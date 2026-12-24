# Reduction to a single conjugate pair

`kpTraceQuadratic w` is the real quadratic $X^2-2\Re(w)X+|w|^2$.
After mapping to the complex numbers its roots are $w$ and $\bar w$,
counted with multiplicity. For a regular real spectrum containing such a
nonreal pair, division by this monic quadratic gives a real monic cofactor.
Mapping the division identity to the complex numbers and cancelling the
quadratic identifies the cofactor with the product over the remaining indices.

`RealSpinPairStep m c` is an internal sufficient condition for the real
orbital comparison. For an Abel pair, fix a regular $x$ with regular square
and characteristic polynomial $p$ times this quadratic, with $p$ monic and
both parts of $w$ nonzero. Suppose that replacing the pair by any two
distinct positive real numbers outside a fixed finite set gives regular
matrices with regular squares and matching orbital integrals for a common
sign $s$. The condition asks for matching at $x$ with sign
$s\operatorname{sgn}(\Re w)$.

`RealSpinPairStep.orbitalIdentity` uses strong induction on the number of
nonreal entries. The split comparison gives the base. Otherwise one extracts
a nonreal conjugate pair. The finite exclusion set in `KPTraceReplacePair`
keeps the squared spectrum injective. Replacing the two entries reduces the
count and removes the specified sign factor, so induction supplies the
hypothesis for every replacement. This proves the orbital identity under
the single-pair condition. `kpTraceArchPowers_of_pairStep` combines it with
the rank-two identity and the reduction in `KPTraceSpinOrbitalIdentity`,
leaving only this condition in ranks at least three.

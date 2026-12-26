# Characters of twisted inductions and their phases

`inducedOmegaCharacter` proves `InducedOmegaCharacterStatement`.
In the decomposition of a full Levi element as $m\exp Y$, the split
factor acts by a scalar. Hence any closed subspace invariant under the
zero Levi is invariant under the full Levi. Restriction therefore preserves
irreducibility, as well as unitarity. `irreducibleUnitaryMultiplicity`
gives a linear bound for the restricted representation and
`hasKTypeMultiplicityBound_normalizedInduction` passes it to the induction.

For an element $k$ in a compact subgroup the values of the continuous
height on the powers of $k$ are bounded. They equal $mH(k)$ for the
$m$-th power, forcing $H(k)=0$. Thus every height twist has precisely
the same spaces of compact-type intertwiners. Applying `omegaCharacter`
to the twist now supplies the distribution.

The remaining arguments work with any simultaneous multiplier on the
ordinary and twisted actions. Multiplying the point operator by a phase
$a$ multiplies the vectorwise integrand by $a$ in every chart. Trace
linearity gives the phase formula.

Suppose that a unit $U$ of the commutant conjugates the point operator
to $a$ times itself. Commuting $U$ through the vectorwise integral in
the base chart gives $US=aSU$ for the integrated operator $S$ of the
modified representation. Cyclicity makes the trace of $USU^{-1}$ equal
to the trace of $S$. Hence $(a-1)\operatorname{tr}(S)=0$, proving
vanishing when $a\ne1$.

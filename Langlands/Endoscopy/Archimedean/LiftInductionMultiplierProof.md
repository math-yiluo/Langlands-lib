# Unitary multipliers and the induced twisted trace

`liftInductionMultiplier` proves `LiftInductionMultiplierStatement`. The
calculation concerns the transport in Waldspurger, *La formule des traces
locale tordue*, §§2.8–2.9, pp. 40–42, for the character changes used in
Mœglin–Waldspurger IV.1.2 and IV.1.6. It compares a given ordinary intertwiner
$J$ from the induction for $Q$ back to that for $P$ with its conjugate
$J'$ below. It makes no assertion about an independent normalization of
that operator.

Write $\delta$ for the chosen point of the lift, $\chi$ for the group
character of the multiplier, $z=C(\delta)$ and $\theta=\operatorname{Ad}(\delta)$.
The two modification maps $V,W$ intertwine the original actions multiplied
by $\chi$ with the modified actions. Consequently $J'=VJW^{-1}$ intertwines
the modified actions. The relation
$$
\chi(\theta(g))\omega(g)=\omega'(g)\chi(g)
$$
gives continuity and unitarity of $\omega'$ and shows that $zA$ intertwines
the shifted inducing representations with twisting character $\omega'$,
where $A$ is the original fibre operator.

For the original unitary transport $U$, set $U'=zWUV^{-1}$. To check its
section formula, pull a modified section back by $V$, transport it by $U$,
and apply $W$ to the resulting section. The displayed character relation
at $g=x^{-1}$ gives the required factor at the argument $\theta(x)$.
The positive normalizing constant for $U$ works unchanged, and $U'$ is
again a unitary equivalence because $z$ has norm one. Composition with $J'$ now gives an induced point operator $T'$,
unique by uniqueness for fixed return operator, and
$$
T'V=zVT.
$$
Writing any point as $g\delta$ and using $C(g\delta)=\chi(g)z$ extends this
identity to the entire twisted space.

Finally `OmegaRepresentation.hasTrace_iff_of_isometry` transports the
integrated operator through a unitary equivalence. The vector integrals
commute with the isometry, and `isometryConj` preserves trace class and
operator trace. Applying this in both directions identifies the trace of
the new extension with that of the modified old extension. The formula
`OmegaRepresentation.hasTrace_modify` moves the factor $C$ onto the test
function in any chart.

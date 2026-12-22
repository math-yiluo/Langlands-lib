# Testing fixed-centre uniqueness on one discrete decomposition

This is an internal consequence of the exceptional alternative in
`KPFixedCentreExceptionalAlternative` and the unitary intertwining argument
of `KPFixedCentreFamily`. Fix the quotient measure, a cover, the central
character $\Omega$, the comparison isomorphisms of completions and an
ordinary cuspidal realization $S$. Denote the three distinguished finite
places by $a,b,w$.

`HasLiftIsolation` is a condition on a set $\mathcal B$ of subspaces. If
$X\in\mathcal B$ is a discrete genuine lift at all finite places in the
specified sector, then any member $Y$ of the same set that is a discrete
genuine lift in this sector almost everywhere and has elliptic components
at $a,b$ equals $X$. In particular the condition is vacuous in the absence
of a full member. It imposes no supercuspidality on the competitor.

## Passing from members to arbitrary subspaces

`HasLiftIsolation.uniqueFiniteLift` uses an orthogonal family of irreducible
subrepresentations whose closed sum is the discrete part. Suppose there is
a full member $X$ and isolation holds. For an arbitrary competitor $Y$,
consider a member $W$ other than $X$. If $Y$ and $W$ are not orthogonal,
the identity operator gives a nonzero pairing. Irreducible unitary
intertwining supplies an isometric equivalence from $Y$ to $W$. It
transports genuineness, the central action, both elliptic witnesses and all
the isotypic witnesses at the places of lifting. This would force $W=X$.
For $y\in Y$, subtract its orthogonal projection on $X$. The difference
belongs to the discrete part and is orthogonal to every summand, hence
vanishes. Irreducibility now gives $Y=X$. This is the projection argument
of `IsKPDiscreteFamily.eq_of_single` applied to the whole discrete part,
which may contain other central characters.

## Two necessary and sufficient exclusions

`HasUniqueFiniteLift.isolation` assumes the ordinary components at $a,b$
are essentially square integrable and $w$ differs from both. A full lift is
itself an eligible competitor. So is a member whose only failure occurs
at $w$. Uniqueness therefore implies isolation and rules out the latter
member, which is required by `HasThreeExceptionalMembers` in order $(b,w)$.

`uniqueFiniteLift_iff_isolation` fixes any one complete orthogonal family
as above. It uses the hypotheses of `alternative_of_switchingTransfer`,
including matched source powers, local lift existence for irreducible
metic components, supercuspidality at $a$, essential square integrability
at $b,w$, and the indicated local transfer, together with essential square
integrability at $a$. Under these hypotheses `HasUniqueFiniteLift` is
equivalent to the conjunction of isolation and the exclusion of simultaneous
three-member configurations in orders $(b,w)$ and $(w,b)$ in this family.
Indeed the latter exclusion forces a full member by the exceptional
alternative, after which isolation suffices. Neither exclusion is assumed
for any other decomposition.

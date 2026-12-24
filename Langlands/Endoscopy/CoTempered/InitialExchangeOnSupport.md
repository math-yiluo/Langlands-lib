# Isolated classes of even multiplicity on the support of induction

The discrete condition `InitialDiscrete` comes from [InitialExchange](InitialExchange.md). The splitting hypothesis here applies to inductions with an occurring member.

`InitialExchangeOnSupportStatement` isolates the final calculation in Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, Proposition 5.4, p. 398, used for the character in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.2.2(2), p. 123.

Let $b$ occur only at length one, with positive even multiplicity. All other length-one multiplicities are at most one. Every occurring block of length at least two has multiplicity one and vanishing full derivative. The assertion is that the Aubert dual is tempered with the same parameter, and its value at $(b,1)$ is the negative of the original generator value.

The hypotheses are the derivative criterion, restriction of the old packet character under unitary induction $I$, commutation of Aubert duality with $I$, and `InitialRankOneOnSupport`. The latter requires the given representation to occur in induction from a smaller tempered member under the stated isolation and multiplicity conditions.

Let $t$ satisfy the multiplicity and vanishing conditions `InitialDiscrete` with $b$ absent. For each member $\sigma$ occurring in $I[t]$, the two further hypotheses require a splitting of $I[t]$ into two constituents with opposite values at the new generator, reciprocity for each, and the alternating formula $[\sigma]+[\widehat\sigma]=IF[\sigma]$, with $F$ the Jacquet operator at zero. In particular both requirements are vacuous if $I[t]=0$. This allows the operator on a table to vanish on families of the wrong type. The result does not assert the applicability of the rank-one formulas to a particular family of groups.

The field `splitAt` takes the member and the inequality $[\sigma]\le I[t]$.
The lemma `InitialRankOneOnSupport.split` takes the corresponding existential
hypothesis `occ`. Its default proof uses a membership inequality already
in context. In the first-pair calculation this is precisely the inequality
from removal. At a degree cutoff a discarded column is zero, so no member
can supply that inequality.

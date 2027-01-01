# Nonelliptic failures and uniqueness for two auxiliary pairs

`HasFiveNonellipticFailures` describes five members of a family in the
discrete spectrum of the fixed central character. Two have exact failures
$\{b\}$ and $\{w\}$ respectively. The other three are distinct and have
exact failures $\{b,w\}$. The first double shares its model at $w$ with
the member missing $w$ alone, the second shares its model at $b$ with the
member missing $b$ alone, and the third shares its model at $b$ with the
first double. At **each** failure the component admits a nonzero elliptic
star value but has no character lift to an essentially square-integrable
ordinary representation.

`jointUniqueFiniteLift_iff_no_five` fixes a complete orthogonal family of
irreducible subrepresentations for a nonzero finite invariant quotient
measure. Take three distinct discrete series places $a,b,w$, with a
supercuspidal witness at $a$. Assume the rank, split centre, spherical
source, compatible central character, completion identifications, finite
character lifts and switching transfer of the theorem. Then the two
`HasUniqueFiniteLift` conclusions for $(a,b)$ and $(a,w)$ together are
equivalent to the following conditions on the family.

* At most one weak lift is elliptic at $a,b$ and at most one is elliptic
  at $a,w$, counted separately.
* `HasFiveNonellipticFailures` does not hold for $b,w$.

The full lift in either uniqueness conclusion must equal the other since
it is elliptic at all three places. The proof of the criterion uses the
bounds separately. Uniqueness gives each bound directly and rules out the
single failure at $w$ since that member lifts at $a,b$.

Conversely `kpTraceArchPowers` supplies matched source powers, so
`lift_or_positivePairedCancellation` gives a full member or positive paired
cancellation. In the latter case `HasPositivePairedCancellation.five` gives
`HasFiveExceptionalMembers`. Under the bound at $(a,b)$, weak lifts in the
family matching at $a$ and elliptic at $b$ form a subsingleton. They have
finitely many elliptic types there. The same argument applies at $w$.
Use these two sets as the exclusions in `HasFiveExceptionalMembers`. Every
witness matches at $a$, so avoidance makes every failed component
nonelliptic. This contradicts the second condition. A full member therefore
exists, and `HasAtMostOneCompetitor.uniqueFiniteLift` applied twice extends
uniqueness to all the specified discrete subspaces. This criterion alone
does not establish the two bounds or exclude the five failures.

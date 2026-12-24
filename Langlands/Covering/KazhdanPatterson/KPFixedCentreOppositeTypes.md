# Matching the elliptic competitors by finiteness at the opposite place

`HasFiniteDoubleTypes` imposes `HasFiniteOppositeTypes` in both orders at
$b,w$ on the weak lifts in a family $\mathcal B$ that are nonelliptic at both
places and match outside $Y$. It requires this for each finite $Y$ omitting
$a$. The finite sets of characters may depend on $Y$ and on the individual
test at the opposite place. Exchanging $b,w$ preserves the condition.

## Single exceptions

`HasNonellipticAlternative.single_of_finite` uses just the order with a test
at $w$ and characters at $b$. Assume $b\ne w$, auxiliary discrete series at
$a$ and at most one weak lift in the family elliptic at $a,w$. In the
sequence case of `HasNonellipticAlternative`, the members are nonelliptic at
$b$, have pairwise distinct characters there, and are detected by one fixed
elliptic power test at $w$. All match at $a$ and hence are elliptic there.
The competitor bound allows at most one term elliptic at $w$. Discard a
prefix through that term if necessary. The resulting injective sequence of
characters at $b$ contradicts finiteness for the fixed test. The other case
gives `HasSingleRayException` at $w$.

`HasAtMostOneCompetitor.matches_of_single` uses this single exception at
$w$ to identify every weak lift elliptic at $a,b$, under the corresponding
competitor bound and discrete series assumptions. Indeed the exceptional
member matches at both $a,b$, hence is itself such a competitor. This gives
the matching implication at $b$ used in `HasOrbitalProducts.double_span`.

## Application to a complete orthogonal family

`HasAtMostOneCompetitor.singles_of_finite` takes the global data of
`HasAtMostOneCompetitor.triple_or_infinite`, including a compatible fixed
central character, irreducible metic components, finite local character
lifts, matched source powers, the three distinct discrete series places
with supercuspidal source at $a$, and the two competitor bounds. Assume
`HasFiniteDoubleTypes` in that family. If `HasUniqueFiniteLift` fails for
$(a,b)$ it fails for $(a,w)$ as well, since `full_in_family` would give a
full member and hence uniqueness for $(a,b)$. Apply the nonelliptic
alternative in each order and the single-exception lemma above. Both
single exceptions occur in the same family, with traces proportional to
the respective targets on elliptic powers. The finiteness and competitor
bounds remain hypotheses.

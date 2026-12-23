# Isolation and integral cancellation in one discrete decomposition

`HasIntegralControl` asks for a complete pairwise orthogonal family of
irreducible subrepresentations of the right action on the covered automorphic
quotient. In this family a full lift must be isolated among weak lifts with
elliptic components at $a,b$ in the same central sector. For one of the two
orders of $b,w$ the condition `HasFiniteIntegralExceptions` must hold.
For the order $b,w$ this asks for finite elliptic types at $b$ just among
members missing $b$ alone whose associated double exceptions both fail
elliptic finiteness and give integral cancellation at $w$. All exceptional
sets use the star conditions of `HasExactExceptions`.

The proof refines `KPFixedCentreExceptionalControl` with the integral
identity in `KPFixedCentreIntegralException`. The setting has positive
$r$ (linear rank $r+1$), the fixed compatible centre, irreducible metic
components, compatible completion identifications, a supercuspidal source
at $a$ and discrete series sources at the other two distinct places. Assume
local lifting, matched source powers and switching transfer.
`lift_of_finiteIntegralExceptions` enlarges the three places by the finitely
many ordinary bad places. It chooses the transfer data and the fixed-centre
local targets there and uses `commonEllipticComparisons` for the given
decomposition and nonzero finite invariant quotient measure. The two orders
of the last places are instances of `lift_of_integral` in the same family.

With a discrete series witness also at $a$, `uniqueFiniteLift_iff_integralControl`
identifies the condition with the full existence and uniqueness conclusion
for these data. In the forward direction take an orthogonal decomposition.
Uniqueness gives isolation and excludes a member missing only $w$, as it
already lifts at $a,b$. Thus the order $w,b$ works by restriction of
`HasUniqueFiniteLift.finiteExceptionalTypes`. Conversely the previous
existence result supplies a full member. `HasLiftIsolation.uniqueFiniteLift`
then extends uniqueness to all the specified discrete subspaces.

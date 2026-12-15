# Adelic orbital invariance

`similitudeAdelicOrbitalInvariance` proves `SimilitudeAdelicOrbitalInvariance`.
The ordinary and twisted cases use the same argument for conjugate elements.
Let $u$ and $v=q^{-1}u\theta(q)$ have centralizer measures transported from
the rational reference by $e$ and $e'$ respectively. The ordered norm at $v$
is the conjugate by $q$ of the ordered norm at $u$, since the twist has period
dividing the norm length. Under any change of coefficients, a conjugator $c$
from the image of the reference to the first norm therefore gives the
conjugator $cq$ to the second norm, with $q$ viewed over those coefficients.
The prescribed centralizer actions imply
$e'(z)=q^{-1}e(z)q$ after that change of coefficients. The separation
argument of `SimilitudeAdelicCentralizerComparisonProof` detects equality
from these tests. For ordinary conjugacy the twist is the identity and the
norm length is one.

Composition of measure pushforwards gives the centralizer measure at $v$
by conjugation from that at $u$. Uniqueness of the compatible quotient
measure identifies the quotient pushforward, so changing variables in the
orbital integral gives equality for any test.

Now suppose $y$ and $z$ are locally twisted conjugate away from the
stabilizing place. Insert the component of $z$ there in place of the
component of $y$ by multiplying by a single-place adele. The resulting
point remains in the same adelic norm fibre, hence in the norm-one group.
It is locally twisted conjugate to $z$ everywhere. The local detection
theorem `similitudeFibreOrbitLocalGlobal` gives adelic twisted conjugacy.
The assumed product formula centered at $y$ applies both to $y$ and to the
modified point. Every factor agrees away from the changed component, and
at that component the stabilizing identity in the local match gives equality.
Combining the two comparisons proves the assertion.

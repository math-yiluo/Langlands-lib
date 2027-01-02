# Positive proportionality of elliptic traces on the ordinary rank-two group

Let $F$ be a nonarchimedean local field of characteristic zero. Fix Haar
measure on $G=\mathrm{GL}_2(F)$ and use Schwartz–Bruhat tests supported
on its regular elliptic set. These results follow from the ordinary
principal series dichotomy, the special constituent sequence and discrete
trace separation. They concern the sign that can occur in a comparison
of restricted characters.

## Outside the discrete series

`HasRankTwoNonpositiveEllipticTrace` means that on these tests the
character vanishes identically or equals the negative of the character
of a single irreducible essentially square-integrable representation.
The sign describes the coefficient of that character. The trace values
on the tests can be complex.

`rankTwo_nonpositive_of_not_discrete` proves this property for every
irreducible admissible representation $\pi$ that is not essentially
square-integrable. Supercuspidality is excluded by the square-integrability
theorem for supercuspidals. Apply `rankTwo_target_dichotomy`. An entire
principal series has zero trace on these tests by the vanishing of its
local character values and `eq_of_hasLocalValue_of_support`.

In the remaining case order the two inducing characters so their ratio
is the normalized absolute value. By `exists_rankTwoSpecialPair` the
induction in this order contains the essentially square-integrable
socle $X$ and has as quotient the socle $Z$ in the opposite order.
The embedding of $\pi$ identifies it with the socle in its own order.
The first order would give essential square integrability, so $\pi$ is
equivalent to $Z$. Additivity of the character in the short exact
sequence gives the negative of the trace of $X$.

## Comparing with a discrete representation

`rankTwo_equiv_of_positive_elliptic_trace` takes $\pi$ irreducible and
admissible and $\tau$ irreducible and essentially square-integrable.
If $\Theta_\pi=s\Theta_\tau$ on all such tests for one positive real
$s$, then $\pi$ and $\tau$ are equivalent and $s=1$.

Apply `ellipticDiscreteTraceSeparation` with the empty family to obtain a
test detecting $\tau$. This rules out the zero case above. In the negative
case the character of $X$ would equal $-s\Theta_\tau$ on elliptic tests.
Separation with a singleton implies equivalence of $X$ and $\tau$, so
on the detecting test $s=-1$, a contradiction. Thus $\pi$ is essentially
square-integrable. Singleton separation now gives its equivalence to
$\tau$ and the detecting test determines the multiplier.

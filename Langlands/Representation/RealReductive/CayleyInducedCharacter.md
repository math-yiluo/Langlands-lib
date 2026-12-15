# Pointwise induction formula on the attaching Cartan

For a parabolic pair $Q$ with Levi $MA$, write
$F(m)=|D_M(m)|^{1/2}\Theta_\delta(m)$, where the character on the norm-one
subgroup of $M$ is transported to $M$ by `zeroLeviZeroGroupEquiv`.
This defines `normalizedZeroLeviCharacter`. The equality of the Levi and
zero Levi discriminants in `leviGroup_weylDiscriminant` and uniqueness of the
split coordinate give the inducing term at $m\exp X$ as $F(m)e^{\nu(X)}$.

`continuousOn_inducingCharacterTerm` proves continuity on ambient regular
points for a regular inducing character. The discriminant factorization in
`abs_weylDiscriminant_levi` implies that their $M$-components are regular in
$M$. The maps to the two factors are continuous, so one can apply continuity
of the character on that regular set.

Suppose the group satisfies `IsConnectedRealPoints` and is topologically
connected. Assume that the inverse Cayley Cartan of a real root triple is
compact and that $Q$ is attached to the original Cartan. For basic inducing
data and the character hypotheses of `ae_inducedCartanCharacter_pair`,
`inducedCartanCharacter_pair` extends that almost-everywhere formula to every
regular point of the attaching Cartan. Both sides are continuous on its open
regular locus, and Haar measure is positive on nonempty open sets.

In `inducedCartanCharacter_coroot`, let $b=m\exp(tH)$ be such a point,
where $H$ is the split coroot, $m\in M$ and $m$ commutes with the reflection
representative. The normalized induced character is

$$
|D_G(b)|^{1/2}\Theta(b) = F(m)\bigl(e^{\nu(tH)}+e^{\nu(-tH)}\bigr).
$$

Indeed, the reflection sends $H$ to $-H$ and fixes $m$ by conjugation.
The two representatives thus have the same $M$-component and opposite
split coordinates.

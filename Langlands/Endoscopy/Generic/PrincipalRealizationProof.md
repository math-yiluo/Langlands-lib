# Transport of the normalized principal operator

`principalRealization` proves `PrincipalRealizationStatement` by taking
$A=e^{-1}Te$. After applying $e$, its intertwining equation follows from
that of $T$ and the twist compatibility of $\alpha$. The given normalization
now defines a `WhittakerTwist`. The coefficient map of $\ell$ is injective
because `Whittaker.modelEquiv` identifies the irreducible representation
with its coefficient image. Thus `TwistedExtension.ofWhittaker` gives
$A^2=1$ by applying the twist twice to each coefficient.

For the distribution identity, transport the representation along $\alpha$.
The pushed-forward Haar measure is exactly the table measure, so
`twistedDistribution_comp_equiv` evaluates the pulled-back representation
on $f$ by the original one on $f\circ\alpha^{-1}$. Conjugating $A$ by $e$
gives $T$, as is checked on vectors in the image of $e$. The equality of
traces follows from `twistedDistribution_eq_of_equivalent`. The connected
chart has no effect on this side of the comparison.

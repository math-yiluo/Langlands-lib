# Central extension of tame character heights

`OriginMove.central_extension` gives a lattice construction for correcting a
position without changing its root values. Let $G$ have a split pinning with
torus $T$ and Weyl group $W$. Suppose $l$ is prime and does not divide $|W|$.
An additive function on the characters of $G$ with values in rational numbers
of denominator prime to $l$ extends to a linear form on $X^*(T)$ with the same
denominator condition, vanishing on all roots.

Restriction to $T$ is injective because the split component factors through
$T$ and restriction to the split component is injective by
`characterRestriction`. For extension in the opposite direction, apply
`characterLattice.cocenter_coweight_comparison_of_structuralInputs` with both
groups equal to $G$ and cocharacter zero. All roots occur in the condition
at zero. The comparison shows that a weight pairing trivially with all
coroots comes from the cocenter and hence from a character of $G$.
The splitness of the cocenter follows from `cocenterQuotientExistence`
applied to the split maximal torus and the identity field extension.

The sum of all Weyl translates of a weight is fixed by the reflections,
so its pairings with the coroots vanish by the reflection formula. The
corresponding character of $G$ is unique and depends additively on the
weight. Apply the given function to this character and divide by $|W|$.
Right multiplication by a reflection permutes the summands and takes its
root to the negative root, so the resulting form kills that root. Each
reflection fixes restrictions of characters of $G$ by its normalizer
representative. Thus the sum on those restrictions amounts to multiplication
by $|W|$, proving extension. The prime-to-$l$ hypothesis permits the final
division without introducing $l$ in the denominator.

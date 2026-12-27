# Levi twists as characters of the degree-zero group

Fix a finite diagonal lift $U$, and let $C^1$ denote the kernel of
`globalDegree`. Write $Z$ for the original fixed Levi centre and $N$ for
`neutral`. The homomorphism `originalFine` restricts `fineCenter` to $Z$.
It has kernel $N$ in $Z$, by `fineCenter_ker` and `neutral_le`.

Its image consists of the characters of $C^1$ killing `fineRelations M`,
the span of the projected original Levi coroots viewed in $C^1$. In one
direction the associated character of the full coinvariant group kills
all generators of this span. For the converse, lift a character to a fixed
dual torus point by `fineCharacter_surjective`. All the original Levi
coroots have degree zero. Triviality on their classes therefore makes the
point belong to $Z$ by `global_original_center`.

For any Levi cut with the given centre data, `twistEquiv` identifies the
twists $Z/N$ of `traceCenters` with this image by the first isomorphism
theorem. The twist of $z$ evaluates at the class of a geometric
cocharacter $y$ of degree zero as $z(y)$.

For a refinement by a subgroup contained in $N$, `twistCharacter_eq_iff`
translates the twist fibre criterion into equality of these characters.
If $t$ is any representative of a refined elliptic lift $s$ and $\kappa$
is the inducing point, `twistCharacter_apply` gives
$$
\kappa(y)\,\mathrm{twistCharacter}(s)([y])=t(y).
$$
Indeed, for the chosen twist representative $z$, the ratio of $t$ to
$\kappa z$ lies in the refining subgroup. It belongs to $N$ and hence
evaluates trivially on degree-zero cocharacters.

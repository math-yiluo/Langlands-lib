# The residue Galois action on an ordinary perverse stalk

In the generic representation argument of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, proof of Proposition 7.7.4, the representation
on a lisse open is used to extend operators. Here we compare the action
on the adic local system with pullback on the ordinary fibre. This
comparison is auxiliary to that argument.

For $b\in U$ let $t$ be the chosen geometric point over $b$ and let
$\sigma$ be an automorphism of $\overline{\kappa(b)}$ over $\kappa(b)$.
`residuePull` sends a vector of the condensed module fibre to the value
of the corresponding section pulled back by $\operatorname{Spec}\sigma$.
It uses [fieldPullAt](GenericMonodromy.md) with the defining identification
of this fibre with field evaluation after pullback by $t$.

Let $K$ be a perverse sheaf on $U$ with lisse ordinary cohomology.
`genericStalkEquiv_rep` identifies the action of the Galois loop on the
adic local system extracted from $H^{-d}K$ with `residuePull` on its
ordinary stalk, for any natural number $d$. The identification is the
[same comparison](GenericStalk.md) that is natural for all perverse
endomorphisms. To verify this, first work over any algebraically closed
field. The adic comparison sends restriction to `fieldPull`, and
naturality for the counit of the equivalence of sheaf models transports
this equality back to the original module. At the chosen point the
resulting comparison is `adicFiberIso`. On the lisse side the
[formula for a Galois loop](../../Correspondence/Laumon/FieldMonodromyBaseChange.md)
expresses monodromy as restriction of sections. Forgetting the adic
module structure identifies the pullback composition and congruence
maps with those in this restriction.

`CoversMonodromy.of_residuePull` assumes in addition that $U$ is regular,
irreducible and locally Noetherian and $b$ is generic. Under a fixed
linear identification, suppose every `residuePull` on the ordinary
stalk is realized by an element of a given group representation.
Then the representation covers monodromy on the adic stalk. The proof
substitutes the formula just proved and applies
`CoversMonodromy.of_genericGalois`. Identifying pullback on sections
with other descriptions of a group action is a separate problem.

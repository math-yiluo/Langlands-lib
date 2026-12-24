# Restricted roots indexed by root-field embeddings

For the comparison of Mœglin–Waldspurger I.6.3(13), one description of
the auxiliary tori uses Galois orbits and embeddings of root fields.
The inversion sets on the Weyl side use individual roots. `placeEquiv`
identifies these index sets before choosing positive representatives.
Here a root means an indivisible restriction, so two original roots with
equal restrictions give a single index.

Let the splitting field $K/F$ be finite and normal and the overfield
$Ω/F$ normal. The translate of the representative of an orbit by $σ$
is the restriction precomposed with the action of $σ^{-1}$. Two such
translates agree exactly when the corresponding maps from the root
field to $Ω$ agree, by the fixed field description of the stabilizer.
Every embedding has such a lift. This gives `placeRoot` independently
of the lift, and equal translates already force equal orbit indices.
Composition with an automorphism of $Ω/F$ gives the corresponding
translate. In a symmetric orbit the root-field involution gives negation.

`PreservesRestrictions` asks that the action preserve the set of all
restrictions. Under this hypothesis the translates are restrictions,
and any half root would translate back to a half root of the original
representative. Conversely `existsUnique_orbit` gives a translate for
every indivisible restriction, proving surjectivity.

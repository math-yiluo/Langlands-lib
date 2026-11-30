# Entrywise intertwining on product-Levi induction

The normalized induction in stages comparison gives a surjective restriction
from ambient induction to normalized induction inside the coarse Levi.
`productLeviRestrictionMap_eval_entrywise` shows that evaluating a transported
restriction at an entrywise-transformed element applies the coefficient map
to the original value.

`exists_productLeviInductionSigmaEquiv` uses this identity to preserve the
kernel of restriction and descend the ambient operator. Its induced map is
injective because the coefficient map is injective and values determine a
section. It is surjective because restriction and the ambient operator are
surjective. Multiplicativity of the entrywise automorphism gives the
intertwining identity for right translation.

# Root field embeddings in the unramified case

The inversion product of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.2, pp. 28–29, uses the inverse Galois
action. `placeAction` records this action on every embedding of every
root field into the separable closure. The action is locally constant
by openness of the fixing subgroups of the finite image fields and
finiteness of the collection of embeddings.

Suppose the torus splits over both the given finite normal extension
and the maximal unramified extension. `inertia_fixes_character` shows
that inertia fixes each defining character. Hence inertia acts
trivially on the corresponding root field inside the given extension.
Every other embedding is a translate of the base embedding, and
normality of inertia proves `placeAction_inertia` on the entire family.
In particular the inversion set is empty on inertia.

For `PinnedWord`, assume the chosen Springer representative is the same
for equal inversion sets. Both factors of the pinned product then depend
only on `placeAction`. The splitting identity makes the product at the
identity equal to one, so it is also one on inertia. With locally
constant Galois orbit of the conjugator, the torus cochain is locally
constant by injectivity of its geometric embedding. These are two
ingredients of the integral comparison in I.6.3, p. 164.

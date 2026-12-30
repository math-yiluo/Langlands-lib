# Realizing the two orientations on the full group

`MixedSourceOrientationStatement` is an internal representation-theoretic criterion for `Realizable` in the [principal Levi calculation](MixedSourceLevis.md). Work on the common ordered charts at component zero. For a label $q$ let $U_q$ be normalized parabolic induction of the normalized Jacquet module of the restriction of an irreducible label to the identity component. The statement uses the universe `max g r` for representation spaces, so the induced modules fit the same packet table.

Assume $U_q$ has finite length for every standard label and irreducible input. Write $q^*$ for the other orientation, equal to $q$ when there is only one. The second hypothesis allows the identity subgroup to be the whole group. Otherwise it asks for an [index-two presentation](../../Representation/Aubert/Twisted/Extension.md) with an involution $\epsilon$ and an isomorphism of vector spaces $e:U_q\to U_{q^*}$ intertwining the actions via conjugation by $\epsilon$. The data may depend on the label and input.

Then a finite virtual character of the full group restricts to the average of the characters of $U_q$ and $U_{q^*}$. This gives the realization required by the principal calculation. The hypotheses concern the induced representations themselves and leave their finite length and the construction of the conjugating maps as inputs.

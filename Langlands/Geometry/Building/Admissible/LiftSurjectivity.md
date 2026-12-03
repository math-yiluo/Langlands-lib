# Surjectivity of the lift of a quotient homomorphism

For the image factorization of a faithfully flat map into a connected reductive
group, the closed image inclusion is surjective. Smoothness gives reducedness
of the target, so that inclusion is an isomorphism.

`IsDerivedSubgroup.surjective_map` makes the map on derived subgroups
surjective. Its proof uses faithfully flat descent of commutators and the
defining minimality of the target derived subgroup.

The square of simply connected covers now makes the composite of the lift with
the target cover surjective. The generic point of the smooth connected target of
the lift has a preimage along the lift, since the finite covering map has no
nontrivial specializations within a fibre. Thus the lift is dominant and the
flatness and surjectivity results for homomorphisms apply.

These are the preliminary algebraic steps in the proof of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 14.1.1, printed
pp. 493–494, with the lift condition on p. 492.

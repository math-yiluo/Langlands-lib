# Normalization of local triplet characters

`localCharacters` proves `LocalCharactersStatement`. The construction implements
the character of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.1.5 and I.1.13, via its functorial evaluation on tori.

First `characterExtension_spec` gives the extension property for the selected
family. `pinnedParameters_spec` gives its evaluation in pinned coordinates
and continuity on real, complex or nonarchimedean rational points. For any
other presentation, uniqueness of the extension identifies the reductive
families. Uniqueness in pinned coordinates then identifies the resulting
homomorphisms on central Weil classes.

Given a torus law with the inverse evaluations, invert the first family of
characters pointwise. Its values are continuous by continuity of inversion
in $\mathbb C^\times$. Inverting the equalities for cohomologous cocycles and
for pullback proves the two other compatibility laws. This family extends
the second torus law, and the inverse homomorphism in the character group
realizes it in pinned coordinates. Applying uniqueness to this realization
proves the inversion formula for each triplet. Finally use the three
inversion identities of `TorusLLC.Laws`, `TorusLLC.Real` and `TorusLLC.Complex`.

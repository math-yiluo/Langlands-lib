# Transport of the tensoring functor

`transportCentralCharacter` carries a function on the center of the universal
enveloping algebra along a Lie equivalence by composition with the inverse
equivalence on centers. `lift_enveloping_apply_of_intertwines` extends the
intertwining identity from Lie generators to the enveloping algebra by its
universal property. Conjugation consequently preserves each power of a central
operator minus its character value. This identifies the corresponding
generalized eigenspaces.

`IsTensoringImage.of_intertwines` takes compatible equivalences on the groups,
Lie algebras and three representation spaces. The tensor product of the
equivalences on the two factors intertwines the tensor actions, as checked on
pure tensors and extended by additivity. Conjugating the defining injection
intertwines the group and Lie actions and carries its range onto the generalized
eigenspace for the transported central character.

This comparison follows from the definition of the tensoring functor in
Knapp, *Representation Theory of Semisimple Groups* (1986), §X.9, printed
pp. 375 and 378.

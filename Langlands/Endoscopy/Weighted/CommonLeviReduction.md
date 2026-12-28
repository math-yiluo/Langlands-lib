# The preimage Levi reduction on the common chart

This module applies the derived change of cover for the normalization comparison of Mœglin–Waldspurger I.6.3 (13), p. 164, to a particular twist of the common chart. The full torus and its orbit embedding are those of `CommonLeviPlacement`.

`commonSquare` identifies the original maximal torus with the torus in the full placement by the identity. For a Levi cover and the ambient cover, `PinningWords` specifies the adjoint coordinates and the action of the twisted origin on them, a conjugator in the image of the Levi cover, root groups in the dual Levi, and rank one presentations for the group and Lie products. These hypotheses refer to the large pinning and the original chart.

`derived_sc` uses the face cocharacter and the given identification of the upper group with the inverse image of the face Levi in the centralizer cover. Its derived subgroup is simply connected by the split centralizer theorem. Separately, the twisted split component of the original Levi gives a split torus morphism whose centralizer is that Levi. This supplies `LeviPinningSquare.restriction`. Extending its smaller pinning recovers the original pinning, which proves the extension identity required in `reduction`.

`reduced` uses the lift from the common upper group to the full cover. `reducedGroupWords` and `reducedLieWords` retain the lists and coefficients on both sides. The relative constant of `fullTorus` equals the one on this smaller matched pinning by `PinningWords.relative`. Hence `normalized` gives value one if the smaller realization has the bundle of an unramified reference. The existence of the rank one presentations, dual root group data and compatible realizations is outside this construction.

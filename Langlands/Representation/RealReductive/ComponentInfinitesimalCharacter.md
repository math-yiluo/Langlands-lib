# Infinitesimal character from an identity component constituent

Let $G$ be a real reductive group of inner type and $H$ its identity component.
Suppose $\pi$ is irreducible and admissible and there is a continuous injective
$H$-intertwiner from a nonzero Hilbert representation $\sigma$ to $\pi$.
If the Harish-Chandra module of $\sigma$ has infinitesimal character $\chi$,
then `hasSpecifiedInfinitesimalCharacter_of_component` identifies the character
of the canonical Harish-Chandra module of $\pi$ as `componentCharacterPullback`
applied to $\chi$. The pullback uses the Lie equivalence to the identity
component, complexified and extended to the enveloping algebras.

This is an internal consequence of the scalar action in
`irreducibleAdmissibleCharacters` and the transport of enveloping actions in
`Bridge.HarishChandraTransport`. The main point is to compare the two canonical
Harish-Chandra spaces when the intertwining identity holds only on $H$.
Compactness gives a finite cover of $K$ by translates of $K\cap H$ because
$H$ is open. The image of a $(K\cap H)$-finite vector thus has its $K$-orbit
in a finite sum of finite-dimensional spaces. Admissibility makes it smooth.
This defines `componentHarishChandraMap`. The formula for the exponential in
$H$ and continuity of the intertwiner give compatibility with Lie derivatives,
first over the reals and then after complexification.

Density provides a nonzero vector in the Harish-Chandra space of $\sigma$.
For each central element the two scalars act identically on its image by the
enveloping intertwining identity. Injectivity makes that image nonzero, so
cancelling the vector gives equality of the characters.

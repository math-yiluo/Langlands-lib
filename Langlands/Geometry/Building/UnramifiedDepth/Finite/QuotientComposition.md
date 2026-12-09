# Cancellation of a common upper Moy–Prasad comparison

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1(1), p. 474, asserts that the Moy–Prasad isomorphism is
compatible with unramified algebraic extensions. Its proof constructs the
isomorphism over the maximal unramified extension and descends it to the
base field by taking the Galois-fixed points of the two quotients (p. 476).
Two such descended homomorphisms, over a base field and over an
intermediate field, can be compared through the common homomorphism over
the upper field. This module proves that cancellation step for a tower of
maps of depth groups and Lie lattices. If both lower homomorphisms commute
with the common upper one and the deeper Lie lattice is reflected from the
intermediate level, then the square between the two lower homomorphisms
commutes.

`MoyPrasadHom.mapLieQuotient_injective_of_reflection` tests the kernel on a
representative of a class. A representative mapping into the deeper lattice
already belongs to the deeper lattice downstairs by the reflection hypothesis.
`MoyPrasadHom.commutes_of_comp` uses the two given commutative triangles to
identify the two images of each element in the common upper Lie quotient. The
point maps compose on elements, and the Lie quotient maps compose on
representatives. Injectivity gives equality in the intermediate Lie quotient.

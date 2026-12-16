# Functoriality of the local Picard group

`Picard.functorOfTwists ht J` is the commutative group valued functor
of framed \(J\)-torsor classes on affine tests, for an affine, flat,
locally finitely presented commutative group scheme \(J\) on the disc.
Here `ht` is the existence assertion for twists. The underlying
functor of sets is definitionally `grassmannian J`.

Given a map of test algebras, pull back the contracted product to the
new disc and identify the pulled-back group with the group on that
disc. To check the output frame, the pullback adjunction takes each
new frame to the old one precomposed with the map of punctures.
The formula for the pullback of the representative map therefore
identifies the two resulting frames. This proves compatibility of
multiplication with base change. The identity is preserved by
functoriality of the class of a loop. The functor laws then follow
from those of the Grassmannian.

This gives the local functor of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.3, over the residue ring before restriction of
scalars. The construction uses all test algebras. Its inputs do not
include an ind-scheme presentation.

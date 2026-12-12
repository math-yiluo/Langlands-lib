# Evaluation of primitive covectors on affine tests

The affine points of an affine commutative group scheme over a field \(k\)
can be computed as homomorphisms from its coordinate Hopf algebra into the
test algebra, with convolution. `affinePointEquiv_comp_coeff` identifies
change of test algebra with composition on the values of the coordinate
map. `affinePointEquiv_comp_hom` identifies postcomposition by a group
homomorphism with precomposition by its Hopf pullback.

Evaluating the entries of a primitive covector defines a group homomorphism
from convolution-valued points to the additive group of full Witt
covectors on the test algebra. The coproduct identity for primitive
covectors proves the multiplication law. Evaluating the convolution unit
gives zero by cancellation.

This evaluation is the interpretation of the primitive module as
homomorphisms to the covector functor in Jean-Marc Fontaine,
*Groupes p-divisibles sur les corps locaux*, Astérisque 47–48 (1977),
Chapter III, §§1.2–1.5, pp. 125–129.

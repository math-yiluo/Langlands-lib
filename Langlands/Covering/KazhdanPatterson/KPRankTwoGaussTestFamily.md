# Finite factors of the rank-two Whittaker test family

The finite test vectors in Kazhdan and Patterson's rank-two Whittaker
calculation (*Metaplectic forms*, §II.3, pp. 128–130) use the local
Borel-normalized inducing character. `gaussTameTestVector` is the spherical
vector for that character. Outside \(S\), the character is trivial on the
torus part of the lifted integral level. The spherical vector therefore takes
value one at the identity, is right invariant under the level and is left
invariant under the canonical upper splitting.

At a place in \(S\), `exists_gaussWhittakerTestFamily` uses the Kubota cell
vector. Its support is contained in the product of the inducing torus, the
local Whittaker unipotent subgroup, the split congruence level and the reversing
Weyl representative. Its value at that representative is one. Every
upper-unipotent \(2\times2\) matrix is the transvection given by its upper
right entry. Uniqueness of the lifted root homomorphism then identifies the
upper root lifts used in the cell construction with the full canonical upper
splitting.

The resulting family combines these finite functions with arbitrary supplied
infinite factors. Its finite components are nonzero and satisfy the left
normalized torus law and the left upper-unipotent law.

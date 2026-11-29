# Automorphic functions on translated Levi fibres

The restriction \(m\mapsto \phi(mk)\) is the unnormalized part of Delorme’s Levi restriction (3.5), §3.3, p. 14. If \(\phi\) is automorphic on the parabolic quotient, the restriction is automorphic on the rational quotient of the Levi, for the restricted matrix representation and the compact subgroup induced by \(K\). [On the spectral theorem of Langlands](https://doi.org/10.1016/j.aim.2023.109107)

`isAdelicSmoothFunction_translatedLeviRestriction` computes each infinite slice as a restriction of a translated smooth slice. At the finite places it pulls the original open level back along the Levi map conjugated by the finite part of \(k^{-1}\). The compact finiteness argument uses conjugation by the infinite part of \(k^{-1}\) to express every restricted compact translate as the restriction of an ambient compact translate.

`isCenterFiniteFunction_translatedLeviRestriction` applies the finite parabolic homomorphism on the actual archimedean enveloping centers. The ambient slices are invariant under the infinite points of the parabolic radical. The cofinite annihilator extends through the finite homomorphism and kills every restricted slice at the fixed translate. `automorphicLeviRestriction` combines these properties with rational Levi invariance and the moderate growth bound for the restricted representation.

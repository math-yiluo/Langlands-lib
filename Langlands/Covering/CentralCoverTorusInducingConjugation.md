# Rational conjugation of smooth torus inducing data

Let \(s\) be a rational conjugating point and \(b\) its image under the rational
splitting. Suppose the parabolic and Levi presentations are related to their
conjugates by isomorphisms compatible with the inclusions.
`IsCoverTorusInducingCharacter.conjugate` transports the inducing subgroup by
conjugation by \(b\) and pulls the character back along inverse conjugation.
Projection intertwines conjugation by \(b\) with conjugation by the adelic image
of \(s\). The adelic Levi image and its centralizer condition therefore
transport together. The equality `coverRationalLeviImage_conjugate` transports
triviality on the rational Levi lift. Continuity follows from continuity of
inverse conjugation, and faithfulness follows from preservation of the kernel.

`halfModulusParameter_restrict_iso` compares the determinants of the adjoint
representations along the isomorphism of parabolics. At a point in the inducing
subgroup, projection lies in the adelic Levi image. The Iwasawa height there
is the character logarithm of a point in the parabolic. Functoriality of the
parameter power identifies the two half-modulus values.

`coverTorusInducingConjugation` then applies `coverSmoothTorusLeftTranslation`
to \(\phi(b^{-1}g)\), with the left invariance subgroup conjugated by \(b\).
The right compact-finiteness condition follows from
`IsInfiniteSubgroupFinite.leftTranslate`. The Iwasawa compact and the right
subgroup at infinity are the same in both presentations.

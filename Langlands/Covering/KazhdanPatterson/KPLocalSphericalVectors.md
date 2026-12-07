# Local spherical vectors in the Kazhdan–Patterson cover

At a tame place, local Iwasawa decomposition writes a cover element as a
torus lift, a canonical unipotent lift, and an element of the lifted integral
level. This is obtained from the matrix Iwasawa decomposition by lifting the
unipotent and level factors. If a product of the first two factors lies in the
lifted level, its diagonal and inverse diagonal entries are integral. The
canonical lift of the resulting integral unipotent factor belongs to the
lifted level, so the torus factor belongs to it as well.

Kazhdan and Patterson use a normalized spherical vector at every place outside
the chosen finite set in their factorization of Eisenstein sections
(*Metaplectic forms*, §II.1, p. 109). Let \(H\) be a subgroup of the local
torus preimage and let \(\chi\) be a character of \(H\) that is one on its
intersection with the lifted level. The function `kpLocalSphericalVector`
takes the value \(\chi(m)\) on a product \(muk\), with \(m\in H\), \(u\) in
the canonical lifted upper unipotent group and \(k\) in the lifted level. It
vanishes elsewhere.

At a tame place, comparing two factorizations \(muk=m'u'k'\) puts the product
of \(m'^{-1}m\) and a lifted upper unipotent in the lifted level. The
torus-component lemma puts \(m'^{-1}m\) itself in the level, so both
factorizations give the same value. The torus normalizes the lifted
unipotent group. This gives the left \(H\)-character law, left unipotent
invariance, and right level invariance of the function.

The character `kpLocalSphericalCharacter` pulls \(\omega'\delta_B^{1/2}\)
back from the adelic product of the local subgroups along the inclusion at
one place. For a lifted level element with diagonal adelic projection, the
diagonal ideles and their inverses are integral at every finite place, and
their archimedean components are one. Thus all their full idelic absolute
values are one. The diagonal formula for \(\delta_B^{1/2}\) makes the half
modulus one there. If \(\omega'\) is one on the local integral torus lifts,
the spherical-vector construction therefore applies to this character.
Compatibility of the local splitting with the adelic block lifts gives the
block unipotent invariance in `IsKPNormalizedSphericalVector`.

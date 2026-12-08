# Naturality of the absolute Frobenius coefficient identification

The canonical absolute Frobenius identification on the small étale
site comes from relative Frobenius on the étale test schemes. For a
morphism of schemes of characteristic \(p\), the two composites of
these relative Frobenius comparisons agree by
`AlgebraicGeometry.Etale.overPullbackIterateFrobeniusIso_naturality`
in `WeilConjectures.SixFunctors.Etale.UpperLowerStar.AbsoluteFrobenius`.
The pullback composition and equality comparisons express this identity
using the chosen geometric base-change functors.

On each étale test object, the component of
`directImageIterateFrobeniusIso` is the sheaf restriction along the
site comparison. Functoriality transfers its naturality to this
direct-image isomorphism. Taking adjoint mates gives
`inverseImageFrobeniusIso_naturality` for the canonical coefficient
isomorphism on inverse images.

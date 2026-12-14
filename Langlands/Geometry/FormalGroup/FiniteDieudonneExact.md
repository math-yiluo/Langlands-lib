# Reflection of affine fppf exactness

`exact_iff` proves the exactness criterion for the contravariant primitive
Dieudonné modules under affine point reconstruction and the natural
primitive Cartier pairing. The forward direction and the kernel and
injectivity assertions on affine points come from
`FiniteDieudonnePointExactness`.

For the remaining lifting assertion, let $q$ denote the proposed quotient.
Its pullback on modules is injective. The fraction field of the Witt ring
modulo the ring is divisible, as seen by dividing a representative
(`divideValue`). Since the Witt ring is a principal ideal domain, this
gives Baer's extension property by extending from a generator of each
ideal. Naturality of the pairing therefore makes pullback by the Cartier
dual of $q$ surjective on modules.

The dual morphism is injective on affine points and hence a monomorphism,
by testing over an affine cover. It is finite and therefore a closed
immersion. Its coordinate map, the transpose of the original Hopf map,
is surjective. Evaluation into the bidual now shows that the original
Hopf map is injective. The Hopf spectrum comparison and the sections
isomorphism for spectra transport this to injectivity on global sections.

The affine test arguments follow `FiniteAffineExactness`. Test the
kernel condition on the affine kernel and on the source of the proposed
inclusion to obtain equality of range functors. Apply
`quotient_of_injective_appTop` with that equality and injectivity on
sections, then `affineExact_of_quotient` to obtain the fppf local lifts.

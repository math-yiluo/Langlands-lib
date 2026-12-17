# The boundary for two integral models

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.11, p. 54,
identifies the geometric points of the kernel in (3.11.1) with a quotient
of integral points. This module constructs the map giving that quotient
for smooth affine commutative group schemes \(J,H\) over \(K[[t]]\) and
a homomorphism \(f:J\to H\) that is an isomorphism over \(K((t))\).

For a \(K\)-algebra \(A\), `genericLoopEquiv` applies the generic
isomorphism to \(A((t))\)-points. It commutes with restriction of
`positiveMap` on \(A[[t]]\)-points. Restriction for the affine group
\(J\) is injective, so `positiveMap_injective` follows. `picardMap`
is extension of the structure group on framed torsor classes.

`picardBoundary` restricts an integral point of \(H\), takes its unique
inverse image in \(J(A((t)))\), then applies `picardClass`. This
construction commutes with changes of coefficients by
`picardBoundary_natural`. The loop class is trivial exactly on integral
loops. Hence the kernel of the boundary is the image of `positiveMap`,
using injectivity of restriction for \(H\). Conversely, a class in the
kernel of `picardMap` represented by a loop comes from the boundary,
since the image of the loop in \(H\) must be integral.

On tests where `ofCoset` for \(J\) is surjective, the first isomorphism
theorem now gives `picardBoundaryEquiv`
\[
 H(A[[t]])/f(J(A[[t]])) \simeq
 \ker\bigl(P(J)(A)\longrightarrow P(H)(A)\bigr).
\]
This applies in particular over algebraically closed fields by
`fieldCosetComparison`. There `picardMap_surjective` also gives
surjectivity on the right by lifting a loop in \(H\).

For arbitrary \(A\), `picardMap_locally_surjective` and
`picardBoundary_locally_exact` use `LocalRepresentativeStatement` to
make these lifts after a faithfully flat extension. Naturality of
extension of structure group keeps a kernel element in the kernel
after that extension. The construction does not require a representable
kernel or an identification with a particular endoscopic morphism.

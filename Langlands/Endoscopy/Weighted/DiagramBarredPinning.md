# Rational chamber and comparison on the barred side

In §5.2, pp. 147–148 of *À propos du lemme fondamental pondéré tordu*,
Waldspurger compares the original connected centralizer with a
quasi-split group carrying a pinned Galois action. The identification
of the two tori need not respect the ordinary Galois actions. Here we
construct a realization for the integral case of §5.4, pp. 151–152.
We keep the underlying connected centralizer over the ground field
and allow its pinning torus to change.

Fix an unramified diagram `Q` and a `DiagramOriginalDirection` `V`
at `P`. Both centralizers have reductive integral models. On the
endoscopic side this is the intersected model `Q.pair.ME`, and on
the ambient side it is `V.model.model`. Applying the quasi-splitness
criterion to their generic and special fibres proves `source_quasiSplit`
and `target_quasiSplit`.

For any base `t` on the neutral fixed torus, `exists_barred` constructs
a `Barred t` on the ambient connected centralizer `P.D`. First,
`starActionQuasiSplit` supplies a pinning with ordinary Galois action
equal to its star action. Then independence of the star action gives
a based root datum equivalence from the pinning on the fixed torus
with base `t`, intertwining the two star actions. `Barred.chamber`
expresses rationality of the new chamber. `Barred.inner` applies
`DiagramStarComparison.innerComparison` to the associated pinned
geometric isomorphism.

`Barred.base` pulls the new base back to `t` using the inverse
permutation of root indices. Thus the pinning constructed by
`rightPin` uses exactly the original base, so the star comparison
applies to it. The endoscopic side uses the identity comparison
on [the actual endoscopic centralizer](DiagramActualPinnings.md).
For given Lie data, `Barred.centralizers` obtains `CentralizerData`
from these comparisons and the two cocharacter identities. The
first holds for `actualReference`. The second compares `L.C.g`
with the fixed torus map after applying the contravariant
cocharacter equivalence from the barred pinning back to the fixed
torus. This equality is still required, as are the Lie data.

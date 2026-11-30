# The numerical Fourier bijection from the lisse Fourier functor

The construction works over a nonarchimedean local field `K` with a
specified separable closure `Ω`, both in one universe `u`.
`HasLocalFourierClassLaws` is a property of an endofunctor `F` of the
category `SimpleFieldLisseSheaves ℓ K` of simple lisse sheaves on
`Spec K`. It requires that `F` be full and faithful. The monodromy
stalks `fieldMonodromyRepresentation ℓ K Ω` of `G` and `F G` obey the
identities `rank F(G) = rank G + sw G` and `sw F(G) = sw G`, where `sw`
is the slope-weighted Swan conductor `ladicSwan`. Every simple lisse
sheaf with monodromy slopes below one is isomorphic to a value of `F`.
For each unramified character there is a lisse sheaf `L` whose monodromy
has rank one and is scalar multiplication by the character, such that
`F (G ⊗ L)` is isomorphic to `F G ⊗ L` for every simple `G`.

`exists_ladicSwanRankShiftEquiv_of_lisseFunctor` has two premises besides
the condition that `ℓ` differs from the residue characteristic: a functor
with `HasLocalFourierClassLaws`, and the Swan comparison
`TransportedLadicSwanStatement` at the universes `u`, `u`, `u + 1` of the
field, its separable closure and the monodromy stalks. The comparison
says that the natural Swan predicate `LadicHasSwan` of an irreducible
class agrees with `ladicSwan` on its representatives. This file assumes
it and does not prove it. The conclusion is a bijection between the
irreducible ℓ-adic classes of rank `k + 1` and Swan exponent `s` and
those of rank `k + s + 1` and Swan exponent `s`, commuting with
unramified twists.

The monodromy equivalence `fieldMonodromySimpleClassEquiv` identifies the
skeleton of simple lisse sheaves with the positive-rank irreducible
ℓ-adic classes. It also identifies tensoring by the specified line with
twisting by the character. The proof conjugates the functor's map on
skeletons by the monodromy equivalence. Full faithfulness gives
injectivity. The stalks are the representatives for the rank and real
Swan identities. For irreducible actions the slope support is invariant
under an actual intertwiner because the kernels and the last breaks
agree. This allows the image property to be tested using a
representative of the class. The lisse tensor comparison gives the twist
equation, and `exists_ladicSwanRankShiftEquiv_of_twist` restricts the
resulting class map to the fixed-Swan strata using the assumed Swan
comparison.

`laumonLadicTwistBijection_of_simpleLisseFunctor` applies this to the
Laurent series field over each finite field. Its premises are the same
Swan comparison and, for each finite field and each prime `ℓ` different
from its characteristic, a functor with `HasLocalFourierClassLaws` on the
simple lisse sheaves over the Laurent series field. The residue
equivalence checks the condition on the coefficient prime. The
comparison of carrier universes
`laumonLadicTwistBijection_of_carrierUniverse` transports the result on
monodromy stalks to the carrier universe in
`LaumonLadicTwistBijectionStatement`.

Laumon (1987), (2.1.2.1), p. 152, identifies the modules with lisse sheaves
by the fibre functor. Théorème (2.4.3)(i) b)–c), p. 163, gives the rank
and Swan identities and the equivalence below slope one for the
local Fourier functor. Henniart (1988), §4.3, p. 510, uses its
compatibility with unramified twists. The functor properties and the
Swan comparison are explicit hypotheses of the implications; this file
constructs no Fourier functor.

The registered sources are Laumon's *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, `laumon-1987-fourier-weil`,
and Henniart's *La conjecture de Langlands locale numérique pour GL(n)*,
`henniart-1988-numerical`.

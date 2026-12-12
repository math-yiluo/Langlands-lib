# Unframed polarized virtual objects in the Harris PEL setting

`KottwitzPointCount.VirtualDatum C P v r` uses the geometric residue field
of the trait at `v` as the algebraic closure of the prime field. The period
is the positive integer `r` itself. Over this field `VirtualTwist` stores an
abelian variety, the arithmetic base map \(\phi\) induced by \(x\mapsto
x^{p^r}\), and an isomorphism \(u:\phi^*X\to X\) in `PrimeToPCategory`.
The equality `arithmetic` allows a given presentation of the base map.
There is no level or finite-field model among the data.

`VirtualTwist.frobeniusP` is `AbelianScheme.virtualFrobeniusP`. The rational
isomorphism `frobeniusIso` composes relative Frobenius with the rational image
of \(u\), in that order. `rational_frobeniusP` identifies the two constructions
by compatibility of rationalization with composition and honest maps.
For a period extension to \(rs\), `virtualFrobeniusP_pow_asHom` gives the
power \(\pi^s\) with the iterated twist. This does not recover the twist at
period \(r\) from one at \(rs\).

The algebra \(B\) of Kottwitz is `A`. Its rational action commutes with
\(\pi\). `Intertwines` tests both actions on rational morphisms. The dimension
is \([E:\mathbb Q]n^2\). The rational polarization \(\lambda\) becomes an
actual polarization after multiplication by a positive integer. Its Rosati
adjoint on the left action is the positive involution of
`D.harrisHodgePELAlgebra C`. The equation `polarized` is
\(\pi^*\lambda=c\lambda\), with `multiplier` equal to
\(p^r c_0\) and `scalar` giving \(c_0\in\mathbb Z_{(p)}^\times\).
Positivity of \(c\) follows mathematically from the polarization and positive
dimension. Neither the order action nor the polarization needs to be integral
at \(p\) in this rational problem.

`virtualDatumOfFixedTuple` forgets the frames at positive trait exponent
\(m\). It takes the underlying localized isomorphism of
`FixedTuple.virtualIso.tupleIso` from the pulled-back second translate to
the first. With \(e\) the Frobenius exponent of the residue field, the period
is \(em\). `traitVirtualTwist_frobenius` uses the prime-local comparison to
identify the resulting endomorphism with `FixedTuple.traitFrobenius`.
`virtualMultiplier_trait` uses \(p^e=\#k_v\) to identify the multiplier with
`FixedTuple.traitFrobeniusMultiplier`. The constructor uses the rational
order extension, an actual numerator of the given polarization and the
trait polarization identity.

The source is R. Kottwitz, *Points on some Shimura varieties over finite
fields*, JAMS 5 (1992), §10, printed pp. 402–404 and §14, pp. 418–419,
with the fixed point construction of §16, pp. 429–430.
`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.

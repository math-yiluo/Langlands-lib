# The arithmetic Kummer character projector

Laumon’s Remarque (1.1.3.7), p. 140, uses the character summands of a Kummer
cover. The module constructs the condensed character projector for the cover
of \(n\)-th roots of a function `f` on a scheme `Y`, with `n` positive and a
global function `ζ` satisfying `ζ ^ n = 1`. The action of `ZMod n` multiplies
the tautological root by the power of `ζ` given by the representative modulo
`n`. The lemmas on Kummer translations in
`WeilConjectures.AlgebraicGeometry.FundamentalGroup.KummerTorsor` give the
addition law. The order `n` is a unit in the condensed coefficient sections
because it is a nonzero integer in the characteristic-zero field of
coefficients. The generic averaging lemma gives idempotence of
`condensedKummerProjector`. Its image is `condensedKummerLine`.

On the punctured affine line, `kummerDeckAction_eq_condensedPull` identifies
pullback of coefficient sections with the adjoint of the monoidal unit
comparison used in the deck endomorphism. For a cover endomorphism over its
base, `coefficientUnit_eq_adjoint` identifies the pullback on the regular
coefficient module with the adjoint of the canonical comparison.
`totalInternalOplax_eq` identifies the corresponding monoidal structures,
and equality transport along the cover relation identifies the final
pushforward map. Reindexing the sum from `Fin n` to `ZMod n` identifies
`kummerProjector` with the generic projector. Taking images identifies the
two Kummer modules.

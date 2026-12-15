# A common trace identity on ordinary and covariant tests

`grothendieckTraceExpansion` proves `GrothendieckTraceExpansionStatement`.
The input is one integral relation in the Grothendieck group of finite-length
Harish-Chandra modules. For each measure and test the proof constructs an
additive homomorphism `Θ` on this group. Its values on the given classes
are the actual traces. Applying `Θ` to the relation gives the required
formula by additivity and compatibility with integer multiples.

## Ordinary tests

`exists_traceHom_of_isOfHilbertRepresentation` uses the construction of
`traceAdditivity`. At a fixed test and Haar measure,
`exists_addMonoidHom_factorSum` sums `TraceAdditivity.hcTrace` over a
composition series. Invariance under equivalence (`hcTrace_congr`) makes
this an additive map on classes.

The given module `X` comes with an equivalence to the smooth compact-finite
vectors of a Hilbert representation `V`. Take a full composition series
of `X` and map it along that equivalence using `seriesMap`. Its endpoints
are still zero and the whole module by linearity and surjectivity.
`factorSum_seriesMap` identifies the two sums. The multiplicity bound and
admissibility give an actual trace by `exists_hasTraceOn_top`, which uses
`globalCharacter` with the Haar measure transported from the top subgroup.
`factorSum_hcTrace` identifies the transported sum with this trace. This
argument permits any representative of the class supplied by the specified
equivalence.

## Covariant tests

For the given irreducible `π`, `irreducibleAdmissibleCharacters` supplies a
continuous central character. Evaluation on a nonzero vector shows that
it equals `ωZ`. The split component is central in inner type, so the
restriction condition makes `χ` continuous and gives split action through
`χ⁻¹` on every representation in the formula.

`exists_sliceTraceHom_of_isOfHilbertRepresentation` fixes a Haar measure
on the split component, which is locally compact as the closed kernel of
`zeroProjection`. With the given Haar measure on the zero group it forms
the product Haar measure on `G` via multiplication. By `splitAverageTrace`
the covariant test is the split average of one ordinary test `F`. Pulling
back the product measure to the top subgroup gives a Haar measure there.
Use the ordinary homomorphism for this measure and `F`. The trace equivalence
in `splitAverageTrace` gives the required values on the split block with
no rescaling. This construction needs no identification of the original
full-group Haar measure with the product measure.

Finally `irreducibleTraceClass` gives the multiplicity bound with constant
one for `π`. Each term uses its own supplied bound. Both evaluations
therefore give `HasTraceOn` witnesses for every term with the original
coefficients.

## Source and scope

Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de
Lie réductifs. II* (1990), §5.2, printed p. 212, use integral generation
and linear forms on the Grothendieck group in their compact-centre
argument. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties* (1992), printed p. 657, uses a standard-character
expansion at a regular infinitesimal character in the evaluation of a
pseudo-coefficient. The proof here starts with the class identity. It
requires neither compact centre nor regularity and uses split averaging
to handle the second test space.

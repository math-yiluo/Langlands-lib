# The away multiplier at a Harris trait fixed point

The virtual Frobenius of a represented fixed tuple induces an endomorphism
of its rational away Tate module. `FixedTuple.traitFrobeniusAwayMap_weil`
proves that this map scales the Weil form by the rational polarization
multiplier of virtual Frobenius. The proof applies functoriality of the
rational Weil pairing to the pullback equation for the polarization.

In an away frame, `FixedTuple.traitFrobeniusAway_multiplier` identifies the
multiplier of any similitude acting as virtual Frobenius with the diagonal
image of that rational unit. The proof compares the two scaling formulas
on a pair of vectors whose standard form is \(1\), then uses injectivity of
the frame's target-line identification.

For the two legs of a Hecke correspondence,
`FixedTuple.traitFramedFrobenius` chooses a similitude from the ordinary
away Hecke double coset in a frame representing the tuple's source level.
Its action is right multiplication in that frame. Its multiplier is given
by `FixedTuple.traitFramedFrobenius_multiplier`.

These are consequences of the description of the virtual abelian variety
at a fixed point in Kottwitz, *Points on some Shimura varieties over finite
fields*, JAMS 5 (1992), §16, pp. 429–430.

# Constructing the regular centralizer uniformly

`pinnedCentralizer` proves `PinnedCentralizerStatement`. The construction
combines the pinned realization in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §1.3.3 with the regular centralizer of §§2.1–2.2.

`ToralTwist.KostantPair.exists_centralizer` starts with an arbitrary
pinned lift, Kostant pair and prescribed split comparison $q$ extending
regular transport. `twistedCentralizerAction` supplies a split comparison
and a descended morphism $r$ acting on quotient objects. Uniqueness in
`regularCentralizerComparison` identifies its split comparison with $q$.
`twistedRegularComparison` proves the extension formula for $r$ and its
invertibility over the regular open. `twistedCentralizerUniqueness` then
identifies every other extension with $r$.

Use `twistedCentralizerStructure` for the affine, smooth, commutative
section group and `twistedRegularGerbe` for smoothness on the regular
open and the coherent neutralization there. Choose the toral dilation and
its descent, the Lie dilation and the descended principal cocharacter.
`twistedCentralizerDilation` gives a compatible action on the section
group. Its comparison also extends regular transport, so the uniqueness
just proved gives compatibility and the square formula for $r$ itself.

`Centralizer.pullback` applies the framed comparison law to two such
structures with the same split maps and split Lie realization, over a
base and its pullback. On any test scheme the group chart carries an
element fixing the section to an element fixing the new section and
transports the value of the comparison.

Finally `goodCharacteristic_split_iff` transfers the field hypothesis to
the split realization of the input datum. Choose the characteristic map
and section by `pinnedKostant`, and then $q$ by
`regularCentralizerComparison`. This precedes any choice of outer torsor.
For every base and torsor, use the existence clauses of `pinnedKostant`
and apply `exists_centralizer` to each resulting Kostant pair with the
lift given by `splitOuterEquiv`.

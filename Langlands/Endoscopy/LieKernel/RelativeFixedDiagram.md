# The relative Lie factor for two fixed diagrams

Fix diagrams \(d,d'\) in the same ordinary context \(C\). Given a proof
that a complex value satisfying `RelativeValue d d'` exists,
`Diagram.relativeFactor` chooses such a value. Under `C.CarriesRoots`,
`Diagram.relativeFactor_eq_iff` identifies its graph with `RelativeValue`.
Existence is an input to this definition. Both diagrams stay fixed throughout.

The construction comes from the expression
\[
   \frac{I(d)}{I(d')}\,\mathrm{III}
\]
in `LieTrace.OrdinaryContext.RelativeValue`. The proof of
`RelativeValue.eq_of_same_diagrams` compares two sets of witnesses for
that relation. `FactorChoice.sT_eq` identifies the two choices of dual
element on each diagram torus. The comparison isomorphism
`IsInvariantQuotient.isoOfSameInclusions` gives a map \(f:U\to V\)
between the two quotient tori compatible with both structural maps.

`FactorChoice.isDualPullback` pulls the character on \(V\) back along
\(f\). The two restriction equations follow by composition. For the
saturation condition, applying the cocharacter map of \(f\) to the
defining integer-multiple relation gives the corresponding relation in
\(V\), with the same integer and covering cocharacter. Thus the pullback
satisfies `IsSUElement` on \(U\), and `FactorChoice.sU_eq` identifies it
with the given character on \(U\) using the root compatibility hypothesis.

In the other direction `RelativeCocycle.map_class_eq` takes the class on
\(U\) to the class on \(V\). Functoriality of the torus pairing
(`hasTorusValue_torusH1Map`) and uniqueness of its value on \(V\)
give equality of the two \(\mathrm{III}\) terms. Finally `FactorChoice.I_eq`
identifies both numerator and denominator, using the connected reductivity
of \(S\) supplied by `C.sc.isCover.isConnectedReductive`.

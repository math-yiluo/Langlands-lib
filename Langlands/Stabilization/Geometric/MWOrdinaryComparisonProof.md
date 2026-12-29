# From class localizations and weighted integrals to hyperspecial independence

`Langlands.Stabilization.mwOrdinaryComparison` proves
[`MWOrdinaryComparisonStatement`](MWOrdinaryComparison.md). The key point is
that the two ordinary problems at \(V\) must use one correspondence of
stable labels for every enlargement, even though each integral table can
supply its own map.

## The ordinary problems at the original places

Fix related inner entries \(i,j\) of the system \(S\) and a `PresentedPair`
for their triplet equality. Keep its two `PermittedSetting`s, with their
common group, central data and test space. For a geometric part \(p\),
write \(s_1,s_2\) for the maps `stableForm p` from the two sets of stable
labels to distributions. Each map is injective. Equality of forms gives
equality of basis vectors by subtype extensionality, then equality of
indices by injectivity of the basis, and finally equality of stable labels.

By equality of the ranges, for each first label \(d\) choose a second label
\(e_p(d)\) with \(s_2(e_p(d))=s_1(d)\). Injectivity of \(s_1\) makes this
map injective. For any second label \(d'\), the reverse range inclusion
gives a \(d\) with \(s_1(d)=s_2(d')\). Injectivity of \(s_2\) now gives
\(e_p(d)=d'\). Thus `matchBasis` gives an equivalence for each part.

For a common semisimple stable class, `classes` supplies a finite set of
parts, two raw test maps agreeing on equal test classes, a common cutoff
and both localizations. Apply `MWClassLocalizationStatement` with the two
ordinary coefficient families. For each equal pair of test classes this
gives a single test witnessing both `RestrictionFromUnits` conditions.
The set of parts was fixed before choosing the tests, as required by
`OrdinaryPair.original`.

## Transport at the added places

For any part \(p\) and finite lower bound \(W_0\), use `PresentedPair.rows`
to choose \(W\supseteq W_0\cup V\). Assuming agreement of the levels off
\(W\), take the given unit coordinates and the split subtori of
`PositionedTables` at the added finite places.

The lemma `corrected` applies `MWGoodPositionStatement` with the adjoint
position, unit and Haar hypotheses. It obtains elements \(g_v,h_v\) putting
the two levels \(K_v,K'_v\) in good position. For each given family of
adjoint transporters \(m_v\) from \(K_v\) to \(K'_v\), it obtains a right
correction \(c_v\) stabilizing \(K_v\). In the original coordinates
\(r_v=m_v c_v\) carries \(K_v\) onto \(K'_v\). Writing \(q_v\) for the
adjoint quotient, the element
\[
 q_v(h_v)\,r_v\,q_v(g_v)^{-1}
\]
fixes the prescribed subtorus pointwise over every test scheme. These are
the two conditions for applying the positioned table to \(g,h,r\). Its
tuple of ambient units is exactly `ambientUnits` for \(m,c\).

If this table supplies a map \(b\) of stable labels, then
\[
 s_2(b(d))=s_1(d)=s_2(e_p(d)).
\]
Injectivity of \(s_2\) and function extensionality give \(b=e_p\) as
functions. Substitute this equality in the second `Fits` witness. Apply
`MWWeightedTransportStatement` to the table's `IntegralTransport` to get
`WeightedTransport` for the same units, elliptic table and two expansions.
Both `Fits` witnesses therefore remain valid. This completes the `rows`
field and hence the construction of `OrdinaryPair`.

## The finite discrepancy set and the conclusion

The second conclusion of `MWIntegralLevelsStatement` takes the two
individual `IntegralLevels` hypotheses and the triplet equality in
`RelatedLevels`. It gives a finite set \(E\) outside which the levels
agree at every finite place outside \(V\). The generators in the two
integral descriptions may differ. This gives the `integral` field of
`System.OrdinaryUnitInputs`. Its other fields are the given ordinariness
of the inner entries and the pairs constructed above.

Finally, use `MWOrdinaryHyperspecialStatement` with these inputs, the same
unit and Haar hypotheses, and the stated conjugacy, transfer, restriction,
recursion and independence results. The conclusion is `System.HyperspecialStatement`,
namely `HEq (S.SA i O) (S.SA j R)` for related entries and heterogeneously
equal classes \(O,R\) at \(V\). The arithmetic presentations and the
comparison results used in this deduction remain hypotheses.

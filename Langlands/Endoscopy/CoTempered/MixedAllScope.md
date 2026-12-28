# The enlarged comparison at good type

`MixedAllScope.AllScopeStatement` is a conditional reduction for case (4c) of Lemma 7.2.3 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [*Local intertwining relations and co-tempered A-packets of classical groups*](https://arxiv.org/abs/2410.13504v3), §7.6, printed pp. 132–136. In the comparisons of Lemmas 7.6.1 and 7.6.2 the smaller mixed parameters have their two $\mathrm{SL}_2$ factors interchanged. This reduction gives the `MixedAllRows.Source` used at good type in both `MixedHead.Enlarged` and `MixedHead.Auxiliary.source`. It does not assert the original scalar equation.

## Data on the common field

Fix the common field, tensor catalog, packet case, mixed pair `P` and Aubert family `U` through the degree of `G`. Use the exchange of the catalog for the flip and require its tensor shapes to agree with the named blocks. Assume `PacketInput G`, standard range, packet coordinates and the Weil choices for `P.x.G`. The infinitesimal classes and their duality must satisfy `MixedAllWeights.Comparison`. Require `U.Assigned` and `U.Star`, the latter being the identity of Proposition 5.1.2 on the co-tempered rows of `U`. No co-temperedness of the whole mixed pair is assumed.

The geometric operators must give `U.J`. Require the one-point property at degree zero outside even orthogonal type and Haar regularity at tempered even orthogonal keys through the given degree. On `P.p` assume the signed Levi relations and involution tests. In even orthogonal type at `P.x` also require the reflection chart and `MixedAllReflection.Sign`. The selected Jacquet data `D` have `D.swap.dual = U.J` and the diagonal key `e` is tempered.

Assume the comparison results collected in `Lemmas` and the geometric operator result `MixedAllOperators.AllOperatorsStatement`. The representation universe of the common table is `max g (u+1) r`. The expansion `E` has mixed block conjugate to the tensor of the given Weil representation of `C.ρ` with $S_{d-1}$ in the Deligne slot and $S_2$ in the Arthur slot.

## Local charts

At good type choose the occurrence map `T` from the catalog. For each component label require `MixedAllGeometry.Charts` on ordered cuts for `P.x` and `P.y` related by `T.move`. This includes the common weighted orbital triples, the group and product charts, the Levi conditions and the induction identities. Also require a `DistinctRows` witness at the field transported to the place of the packet case.

* Its row context has the given lift. For every hatted family of `E` it gives `MixedAllMatching.AtKeys` in both directions on the two marked positive lists. The first list is the whole family at zero. The second omits the last GL copy at the preimage of the flip component.
* For each pair in `MixedAllDistinct.Other`, `LocalOrdered` asks for a listing of the actual twisted source blocks and `AtKeys` on their field representatives, with local solutions only towards GL. This omits repetitions of either marked source, empty factors and the unmarked negative factors with co-tempered target. All uses of `AtKeys` retain the common matching datum and source Levi conditions.

## Conclusion

If the distinguished GL block has good type, there are an expansion, a component equivalence and `MixedAllBranch.Inputs` for the chosen duality. For any comparison with this equivalence and pointwise the same duality, `MixedHead.Moves` holds and the duality agrees pointwise with that of `D.swap`. This formulation allows the comparison to be used before choosing an inner reordering. It follows by aligning the catalog occurrences, using the two marked lists at repeated factors and combining the charted comparisons with the determinant and ordered cut identities.

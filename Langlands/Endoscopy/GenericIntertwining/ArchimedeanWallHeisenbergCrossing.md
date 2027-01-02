# Both orientations of a multipliable unitary crossing

The matrix and spectral comparisons use different choices of endpoint in the negative direction. `CoordinateChart.reindex_rev` reconciles them. The cocharacter of the compact coordinate is $e_i+e_{i^*}$, unchanged when $i$ is replaced by its reverse. The chart keeps its given split element and exponential frames.

For a pinned path in the unitary matrix group with injective level, `unitaryAxisRay_rev` uses the signed coordinate weight and `ReadsRoots.root_neg` to identify the reversed ray. The chamber lift has representative one, so `unitarySplit_matrix` evaluates the transported split vector as the diagonal matrix for $e_i-e_{i^*}$. Reversing the endpoint negates this vector. Together with `shortRoot_ray`, these facts give `unitary_chart` from `Triple.chart_crossing` and the weighted entry bases.

Let $i<j$ with $j=j^*$. For a crossing at the ray of $i$, `unitary_mixed_crossing` takes the chart on $(i,j,i^*)$. For its negative it takes the chart on $(i^*,j,i)$ and reindexes the compact coordinate at $i$. In each case `unitary_mixed_of_chart` applies to the corresponding signed split element and the same compact coordinate action. The conclusion is `MixedRootWithHeisenberg` for the blocks and axis of the ordered fine spectrum.

`standard_unitary_mixed_crossing` specializes to the standard unitary flag and the bases of `MatrixFrame.unitaryFrame`. It uses `RealLevi.IsUnitaryLeviParameter.bounded` and `coordinateAction_of_unitary` to supply boundedness and the compact action on the zero Levi. The hypotheses include an injective level, a pinned path with the usual matrix reading, and the indicated chamber crossing.

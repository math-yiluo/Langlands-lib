# The point fibres of the tautological quotient chart

Let \(G\) be flat and locally of finite presentation over a scheme \(S\),
acting on the left on \(Z/S\). For a scheme \(T/S\) and a pair
\(Q=(P,m:P\to Z_T)\) in the quotient groupoid over \(T\),
`QuotientObject.chartFiberIso` identifies the presheaf represented by
\(P/T\) with the point fibre of `QuotientObject.chart G Z` over \(Q\).
The theorem `FppfTorsor.quotientChartStatement` supplies this isomorphism
as the witness for `QuotientChartStatement` from `TorsorQuotientChart`.
The construction works for all test schemes over \(T\) and uses neither
an affineness assumption nor descent for the quotient.

## Evaluation at the unit

For a test \(b:X\to T\), a fibre point is a map \(a:X\to Z\) over
\(S\) together with an isomorphism \(e:a^*C\simeq b^*Q\) of pairs,
where \(C\) is the chart. Evaluate \(e\) on the pullback \(p_a\) of the
unit section of the chart torsor. The result is a section of \(b^*P\).
Its projection to \(P\) is the desired \(T\)-point with domain \(X\).

To prove bijectivity, `sectionIsoEquiv` first treats any two pairs
\(A,B\) over a common base and any section \(p\) of the torsor of \(A\).
Let \(z\) be its image in the target. By `orbitHomEquiv`, \(p\) gives
an arrow from the orbit pair of \(z\) to \(A\). This arrow is invertible
in the groupoid. Precomposition with it and a second application of
`orbitHomEquiv` identify isomorphisms \(A\simeq B\) with sections of the
torsor of \(B\) over \(z\). The inverse law of `trivializationEquiv`
shows that the resulting section is precisely the value at \(p\).

In the chart, the unit maps to the tautological section, which projects
to the identity of \(Z\). The projection formula `restrict_fst` therefore
shows that \(p_a\) maps to the section of \(Z_X\) corresponding to \(a\).
For fixed \(a\), evaluation gives exactly the sections of \(b^*P\) whose
image in \(Z\) is \(a\). Taking the dependent sum over \(a\) recovers all
sections by `Equiv.sigmaFiberEquiv`. Finally the pullback adjunction
identifies these sections with maps \(X\to P\) over \(T\). In reverse,
a map to \(P\) thus determines both \(a\) via \(m\) and the unique
isomorphism sending \(p_a\) to the corresponding section.

## Restriction and universe lift

For \(g:W\to X\), `origin_naturality` compares \(p_{a\circ g}\) with
\(p_a\) using the inverse composition comparison of `reindexComp`.
After projection to the chart torsor both give the unit along
\(a\circ g\), and after projection to \(X\) both give \(g\).
The pullback universal property gives equality. The restriction of \(e\)
uses this inverse comparison on the source, the reindexed isomorphism,
and the forward comparison on the target. The identities
`reindexComp_projection` and `reindex_map_projection` reduce its evaluation
to precomposition of the original point by \(g\).

`pullIso_composite` expresses the coherent restriction `pullIso` by those
three maps. Substituting the slice equation for the specified composite to
\(T\) gives naturality on `T.iteratedSliceBackward`, so `NatIso.ofComponents`
assembles the equivalences. Inverting the evaluation isomorphism, lifting
its values, and using `PseudofunctorHomLift.presheafIso` in reverse gives
the claimed isomorphism for `schemeYoneda` and `Stacks.pointFiberPresheaf`.
The lift retains the map and the full isomorphism in each point.

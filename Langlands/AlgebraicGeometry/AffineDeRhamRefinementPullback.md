# Functoriality of the degree-two pullback and refinement

All schemes are smooth and separated over \(\operatorname{Spec}R\) with finite
affine open covers, and morphisms come with compatible chart assignments.
Morphisms and chart assignments are composed from right to left.

`exteriorCechH2Pullback_comp` states that the degree-two pullback
`exteriorCechH2Pullback` is contravariantly functorial: pulling back along
\(b\colon Y\to Z\) and then along \(a\colon X\to Y\) equals pulling back along
\(b\circ a\colon X\to Z\) with the composite chart assignment \(\beta\circ\alpha\),
where \(\alpha\) and \(\beta\) are the chart assignments of \(a\) and \(b\). It follows from the
composition law `exteriorCechBicomplexPullback_comp` of the bicomplex
pullbacks, functoriality of totalization and of the induced maps on
degree-two cohomology, and cancellation of the identifications
`exteriorCechTotalH2Iso`. `exteriorCechH2Pullback_congr` records that the
pullback depends only on the morphism and the chart assignment.

`refinementH2_eq_pullback` identifies the explicit refinement map
`refinementH2` for a refinement \(V\) of \(U\) with chart assignment \(\beta\)
with the pullback along the identity morphism of \(X\) with the assignment
\(\beta\). On the class of an explicit cocycle both are the classes of the
componentwise restrictions from the assigned original tuple intersections
(`refinementH2_class`, `exteriorCechH2Pullback_mkQ_eq`).

Consequently `refinementH2_exteriorCechH2Pullback`: if an endomorphism
\(\sigma\) of \(X\) over the base has chart assignments \(\tau\) on \(U\) and
\(\tau'\) on \(V\) with \(\beta\circ\tau'=\tau\circ\beta\), then refinement
commutes with the pullbacks along \(\sigma\). Both composites are the pullback
along \(\sigma\) with the assignment \(\tau\circ\beta=\beta\circ\tau'\).

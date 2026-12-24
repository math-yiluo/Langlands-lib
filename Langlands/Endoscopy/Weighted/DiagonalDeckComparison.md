# Independence of the deck projection from the chart

Use the embeddings from `DiagonalOtherChart` and `DiagonalOtherBase`
to view the two charts of a diagonal pencil and their quotients in common
function fields \(E\) and \(F\), respectively. The identifications
\(\mu_n(K)\simeq\operatorname{Gal}(E/F)\) defined in `DiagonalFunctionField`
agree for the two choices of chart. Consequently the projections
\(\operatorname{Gal}(\Omega/F)\to\mu_n(K)\) agree for any compatible tower
\(F\subset E\subset\Omega\). The homomorphism `otherDeckProj` constructs
the projection using the opposite chart from the field embeddings of the
original chart, so the caller can use it with the original algebra structures.

For a function \(x\) on the opposite chart, choose a gluing to a function
\(y\) on the original chart with parameter \(t\). Then \(y=x t^m\) in
\(E\) for some \(m\). The field automorphism of the original chart attached
to a root of unity \(\xi\) acts on \(y\) by its chart action and fixes
\(t\). By `Glues.deck`, the chart translates of \(x\) and \(y\) also glue
with exponent \(m\). Cancelling \(t^m\) identifies the image of \(x\)
with its translate on the opposite chart. This gives `deckEquiv_otherChart`
and hence the formula `deckProj_on_otherChart` in \(\Omega\).

Every element of \(E\) is a quotient of functions on the opposite chart.
The computed action therefore determines the field automorphism, proving
`deckEquiv_other`. Applying the two projections to the same automorphism of
\(\Omega\) now gives roots with identical action on \(E\), so they are
equal by injectivity of the common identification. This proves
`otherDeckProj_eq` and its form `deckProj_other` with the opposite chart
algebra structures displayed.

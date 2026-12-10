# Reduction of normalized flat intertwining to star averages

`KPNormalizedFlatStarIntertwiningProperties` asks for a scalar normalized
value for the flat deformation of each star average over a compact quotient
with invariant probability measure. `HasKPNormalizedFlatIntertwiningContinuation`
expresses holomorphy on the normalization strip and the completed-factor
identity at regular points of the dominant chamber.

`kpNormalizedFlatIntertwining_of_star` derives
`KPNormalizedFlatIntertwiningProperties` from this condition under the
adelic torus hypotheses of `kpIntertwiningStarTransfer`. For a nonzero
section, the transfer gives one source average and a finite set of rational
translates for the chosen evaluation point. The quotient is compact by
`compactSpace_kpStarQuotient`. Summing the scalar continuations at those
translates gives a holomorphic function on the strip. The completed factors
are independent of the translates, so the sum satisfies the required identity
throughout the regular dominant chamber. For the zero section the
intertwining integral and its continuation both vanish.

The reduction uses the star averaging and intertwining comparison in
Kazhdan and Patterson, *Metaplectic forms* (1984), §II.1, pp. 109–110.

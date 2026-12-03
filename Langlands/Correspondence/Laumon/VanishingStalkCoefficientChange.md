# Coefficient comparisons on the vanishing cycles of an arithmetic input

A system `S` with `S.IsFunctorial` defines `S.chartFunctor` from complexes
on the strict chart to complexes on its special fibre. The object part
is the chosen vanishing cycles, and the map part is `S.map`. Its identity
and composition equations are those of `S.IsFunctorial`.

For an arithmetic complex `B` on `X` and a coefficient change `a`, the
map `S.arithmeticCoefficientMap a B` is the composite of `S.coeff a` at
its strict pullback with `S.map` of the scalar comparison at the chart
projection. If the arithmetic nearby coefficient comparison is
invertible, then its first factor is invertible because its second
factor is nearby cycles applied to a pullback comparison isomorphism.
The second clause of `S.IsCoefficientCompatible` gives invertibility of
`S.coeff a` at the strict pullback. Functoriality gives invertibility of
the second vanishing-cycle factor, proving `S.isIso_arithmeticCoefficientMap`.
The action equation for the composite is the fourth clause of
`S.IsCoefficientCompatible`.

`rationalVanishingStalkGalois` applies `rationalPointStalkAction_one` and
`rationalPointStalkAction_mul` to the unit and composition equations
furnished by `S.IsEquivariant` on the vanishing cycles. The final casts use
proof irrelevance for the proof arguments of the comparisons.

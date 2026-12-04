# Reduced connected field fibres of semistable curves

`semistableCurve_fieldFibres` proves that every field-valued fibre of a
semistable curve is reduced, connected and one-dimensional. The geometric
fibre theorem gives these properties after passing to an algebraic closure.
The projection back to the original fibre is faithfully flat. Its
scheme-theoretic dominance descends reducedness, and its surjectivity
descends connectedness. Local Krull dimension is preserved under field
extension. Taking the supremum of the local dimensions gives the dimension
comparison for the entire fibre.

`semistableCurve_geometricallyReducedConnected` applies the field-valued
criteria for the geometric morphism properties. This expresses the geometric
fibre conditions of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2, Definition 6
(printed pp. 245–246, PDF pp. 252–253) for arbitrary field-valued base
changes.

# Induction with products, homotheties and the identity case

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
III.6.1, p. 376, assign to a product the maximum of its factors' integers.
Thus passage to a factor need not decrease the integer. VI.5.6–8,
pp. 699–704, combine the product and equivalence reductions with strict
induction on this integer. `NonstandardFactorizationStatement` gives a
conditional step allowing these reductions alongside VII.9.6–7.

Fix a simultaneous choice `M` of presentations. `M.Below n` is tensor
correspondence at every good set of places over every number field for
all chosen triples of integer strictly below \(n\). A
`Presentation.Decomposition M n` is built inductively by the following
rules, at a fixed field and set of places.

* `smaller` uses the chosen presentation of a strictly smaller triple at
  good places.
* `diagonal` uses a common chart, equal measures, identity toral Lie maps
  and finite stable source slices, as in `NonstandardIdentity`.
* `auxiliary` supplies `AuxiliaryData` of `NonstandardInduction`. This
  involves the exceptional calculation of VII.9.7, possibly with an
  enlargement and the expansions of VII.9.6. In particular the geometric
  expansions, the local weighted inputs, stability and the exceptional
  VI.5.4 comparison from the spectral argument remain hypotheses there.
* `rescale` takes good places, constant regular dimensions and the
  geometric hypotheses of `NonstandardNormalization` for each normalized
  positive rescaling. It gives a decomposition for each normalized
  presentation rebuilt at the same bound with good places, measured
  rows and local conditions. Existence of the rescaling and the new row
  and transfer data is derived in the proof.
* `product` gives two decompositions, diagram factors covering the simple
  vertices as in `NonstandardDiagramProduct`, and the measured product
  and regularity assumptions of `NonstandardDirectProduct`.

Assuming `M.Below n`, any such decomposition of a presentation of integer
at most \(n\) gives `Presentation.Conclusion`, including correspondence,
uniqueness and equality on matching germs. If every chosen presentation
at integer \(n\) and good places admits a decomposition (`M.Factored n`),
then `M.Below (n+1)` holds. Consequently the substitutions of VII.5.9 (1),
p. 831, hold individually and in finite weighted sums for the descended
pairs in `M.Row` of integer at most \(n\).

The assertion does not supply a classification of triples or construct
these decompositions from the good-place hypotheses alone. The rescaling
rule concerns positive scalars in fixed chambers.

# The ambient parameter of a globalization

Arthur, *The Endoscopic Classification of Representations*, §7.4,
pp. 418–419, (7.4.7)–(7.4.8), evaluates the discrete comparison at
the global parameter obtained in §7.2. See also Mok, *Endoscopic
classification of representations of quasi-split unitary groups*,
§8.4, (8.4.1)–(8.4.3), following Proposition 8.3.1. `LateAmbientStatement`
is an internal compatibility result for this specialization. The formulas
for the spectral data are those of `LinearParameters.polynomial` and
`LinearParameters.coordinates` in `HeckeParameter`.

For `Γ : B.Globalization x` with coefficient field `Γ.E : Type`,
`Γ.linear` places the formal sum of actual fixed cuspidal classes in
`LinearParameters (fixedData Γ.c) x.G.degree`. An ambient system `A`
has an involution representing duality or conjugate duality. The
`Late.CuspidalEmbedding` input `j` identifies these fixed classes with
labels in `A` of the same rank fixed by its involution. Write
`ψ = j.parameter Γ.blocks Γ.degree`. The conclusion `Γ.Transport j`
has five parts.

* For a `HeckeRelabel` commuting with duality, changing `j` by that
  relabelling acts on the underlying formal sum by `HeckeRelabel.act`.
* The ambient and original parameters have the same genericity status.
* If local components agree on each parent under `j`, the two localized
  multisets agree. This applies separately to `Γ.comp` at the distinguished
  place and `(Γ.aux v).comp` at each auxiliary place.
* If unramified local parameters agree up to conjugacy on these parents,
  the two polynomials agree for every natural number `q`. In particular
  this transports the polynomial on the right of `HeckeParameter.satake`
  at a good place with the given residue cardinality.
* If each parent's shifted cuspidal coordinates agree as multisets,
  adjoining the Arthur exponents gives the same full multiset. This
  transports the right side of `HeckeParameter.shifts` at each embedding.

The three comparisons require compatibility only on the sum's support.
They apply to `j.relabel τ` with the compatibility hypotheses for that
embedding. The statement assumes the identification of cuspidal systems
and gives no assertion of invariance of spectral data under arbitrary
twists. It supplies neither a realization of unramified local classes nor
a trace comparison.

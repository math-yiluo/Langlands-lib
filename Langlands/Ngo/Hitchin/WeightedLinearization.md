# Homogeneous coordinates for the characteristic scheme

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §4.2.3, p. 58, uses the Kostant section to give a vector bundle
structure to the twisted characteristic scheme. In the proof of Lemma 4.7.2,
pp. 64–65, the bundle splits on a finite étale cover into tensor powers of
the line bundle, with exponents the positive invariant degrees.

`WeightedLinearization δ E w` describes the input to twisting. A finite family
of locally free modules `E i` on `Y` has specified constant ranks and positive
weights `w i`. A `LinearStructure C E` identifies points of `C` on every test
scheme `Z` over `Y` naturally with families of global sections of the pulled
back modules. The homogeneity condition requires that applying the dilation
`δ` by a unit `r` acts on the `i`th section as multiplication by `r ^ w i`.
Keeping an entire module in a given weight permits descent that mixes
coordinates of the same degree. `HasWeightedLinearization δ` quantifies over
the family and weights. An étale cover trivializing the modules is additional
data when required.

For a twist by `D`, `WeightedLinearization.chart_change` follows by applying
homogeneity to the frame transition of `LineTwist.chart`. It gives precisely
the power of the unit comparing the two trivializations of `D`.

`LineFrame.power` starts at the canonical unit isomorphism for pullback and
tensors with the frame at each successor, using the canonical tensor comparison.
`LineFrame.contract` trivializes the factor `D` raised to that power in the
pullback of `M ⊗ D^n`, then applies the right unit isomorphism. The condition
`WeightedLinearization.Compatible` on a linear presentation of a twist requires
that this contraction on global sections recovers the given coordinates under
`LineTwist.chart` for every test scheme and every frame.

# Serre's defect over a local base

Let \(y:Y\to A\) be a family and \(b:\operatorname{Spec}R\to A\) a
map from the spectrum of a local ring. Suppose the pullback \(Y_b\)
is a reduced curve family with simultaneous normalization \(M\).
Let \(t:\operatorname{Spec}K\to\operatorname{Spec}R\) be any geometric
point. Assume also that \(Y_{b\circ t}\) is a reduced curve family.
For any ordinary curve normalization \(\xi\) of this fibre,
`serreDelta_eq_local_rank` gives
\[
  \delta(Y_{b\circ t},\xi)
    = \operatorname{rank}_R H^0\!\left(Y_b,\,
         M_*\mathcal O_{\widetilde Y_b}/\mathcal O_{Y_b}\right).
\]
Here \(M\) in the formula denotes the normalization morphism `M.ξ`.
In particular the right side is independent of \(t\) and \(\xi\).

This is a local form of the constancy used in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §5.1, pp. 90–91.
It follows from base change for sections of the additive defect sheaf
and comparison of normalizations.

The proof writes \(t\) as the spectrum of a ring homomorphism.
`Defect.finite_free` makes the module of sections over \(R\) finite
free. `Defect.sections_equiv` identifies its scalar extension to \(K\)
with the sections for the base change of \(M\). To compare the latter
with the given \(\xi\), the proof equips \(M\) with the trivial action
of the one-element group and applies `compare_normalization`. Pullback
along the resulting isomorphism of normalization diagrams is linear and
bijective by `linear` and `bijective_pull`. Composing the two linear
equivalences and applying `Module.finrank_baseChange` gives the formula.

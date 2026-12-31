# Selection and the one-place embedding

`heckeSelectedFactors` proves `HeckeSelectedFactorsStatement`. Given
`h : K.SingleFactors C`, the localization `K.selected C h` takes its
active set from `fixedLabels` and chooses one local label for each active
label and each $v\in S$. The proof keeps the compact coordinates $C$,
including the point isomorphisms and the test scales.

Fix an active label $\ell$ with datum $e$ and a place $v\in S$. Write
$g'$ for the transport of a local group element $g$ along the coordinate
equality for $(\ell,v)$. Write $p_{e,v}$ for the point isomorphism.
The lemma `insert_single` proves
$$
  \operatorname{insertLabel}(C,\ell,\operatorname{mulSingle}(v,g))
    = \operatorname{ofPlace}_v(p_{e,v}^{-1}(g')).
$$
Indeed, the adelic projections at $v$ both give $p_{e,v}^{-1}(g')$.
At another place of $S$, transport of the identity along the coordinate
equality gives the identity by equality induction, and the inverse
isomorphism preserves it. Outside $S$ both projections are the identity
by the insertion formulas. The result follows by `ext_atPlace`.

Each selected global label has a nonzero outside fixed vector by its
membership in `fixedLabels`. For each chosen local label, `AtFactor`
gives preservation of the inner product and a nonzero continuous linear
intertwiner. Applying the global representation to the insertion equality
gives precisely the equivariance required by `OccursSeparately`. This
supplies `LocalOccurrences` without any joint condition on the intertwiners.

The place data and rows are unchanged, so `CoordinateData` and `RowData`
carry over field by field. With the assumed spherical support on the
selected localization, `SelectedFactorLemmas.localFactors` and the other
lemmas in that package give a row model for the original marking. The
criterion also identifies its tensor coordinates with the retained
coordinates. Only the existence of the model is needed here.

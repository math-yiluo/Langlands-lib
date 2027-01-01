# Changing depth over a tame splitting extension

`Langlands.Endoscopy.Weighted.FacetKPTameSplitProof` proves
`KPLieTameDescentSplitStatement` as `kpLieTameDescentSplit`. The reduction
`kpLieTameDescentSplit_of_positiveDepth` uses the periodicity lemmas of
`FacetKPTamePositive` to pass from positive depths to all real depths.

## The shift

Fix the extension \(l/F\) of ramification index \(e\), the group \(G\), the
split maximal torus hypothesis for \(G_l\), the building data and a point
\(y\in B(G)\). Put \(n=\lceil-r\rceil_++1\), where the subscript denotes
rounding up to a natural number. Then \(r+n>0\), including when \(r\) is a
nonpositive integer. For a uniformizer \(\varpi\) of \(F\), periodicity gives

\[
 X\in\mathfrak g(F)_{y,r}
 \quad\Longleftrightarrow\quad
 \varpi^n X\in\mathfrak g(F)_{y,r+n}.
\]

This uses `mem_lieFiltrationOnBuilding_iff_pow_smul` and
`kpLieFiltration_isPeriodic`, with the integral uniformizer
`LatticeTree.uniformizerInt F`.

## Comparison at positive depth

Apply the positive-depth hypothesis at \(r+n\) to \(\varpi^n X\), keeping
all the field, group, torus, action, embedding and filtration data fixed. The
upper point is \(\iota(y)\). The image vector is \(c X_l\) by
`GenericLie.baseChangeMap_smul`, where \(X_l\) denotes the base change of
\(X\) and \(c\) is the image of \(\varpi^n\) in \(l^\times\).

The ramification index hypothesis and \(\operatorname{ord}_F(\varpi)=1\)
give \(\operatorname{ord}_l(c)=en\). Thus the upper depth
\(e(r+n)=er+en\) has increased by precisely this order. By
`mem_lieFiltrationOnBuilding_iff_smul` and `kpLieFiltration_isPeriodic` over
\(l\),

\[
 c X_l\in\mathfrak g(l)_{\iota(y),er+en}
 \quad\Longleftrightarrow\quad
 X_l\in\mathfrak g(l)_{\iota(y),er}.
\]

Chaining the three equivalences proves the reduction. Applying it to
`kpLieTameDescentPositiveDepthSplit` from `FacetKPTamePositiveSplitProof`
gives the all-depth comparison. The positive-depth theorem takes the
same witness of a split maximal torus in \(G_l\) and uses the same embedding
\(\iota\), so this step imposes no further condition on the group or the point.

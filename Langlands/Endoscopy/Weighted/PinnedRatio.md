# Relative transport between two pinned cells

Let \(z,y\) be regular Cartan points in the same split pinning. A
`SquareRatio` consists of the conditions
\[
 t_\alpha^2=\alpha(y)/\alpha(z),\qquad t_{-\alpha}=t_\alpha
\]
on a family of units. Write \(Q(t)=\prod_{\alpha>0}\alpha^\vee(t_\alpha)\)
in the ambient group. For normalized lifts \(C,D\) from \(z,y\) to fixed
pinned cell targets, `ratio_invariant` proves that
\[
 D Q(t) C^{-1}
\]
is unchanged under simultaneous Weyl translation of both sources, replacing
\(t_\alpha\) by \(t_{w\alpha}\) and using normalized lifts at the new sources.
It assumes the Weyl order and the simple coefficients are units.

This is a relative version of the word calculation in `KostantCorrectionProof`.
For a simple reflection \(s_a\), the representative conjugates the coroots
according to \(s_a\). It permutes the positive roots other than \(a\), while
the factor for \(a\) becomes its inverse because \(t_{-a}=t_a\).
The square relation gives \(a(y)t_a^{-1}=t_a a(z)\), so `step_ratio` gives
\[
 \mathrm{step}(a,a(y)) Q(t\circ s_a)
   = Q(t)\,\mathrm{step}(a,a(z)).
\]
The same square and sign relations hold after reindexing by any Weyl element.
Append one simple reflection at a time, applying `PinnedTransition.reflect`
to each lift. The displayed relation cancels the two new steps in the
relative transporter. Every Weyl element has a simple word, and equality of
Cartan coordinates identifies the translated toral vectors. Uniqueness of
normalized lifts then gives the formula for any specified lifts there.

# Mixed words of translations in split coordinates

`SplitCylinderAction` records the three translation identities on a family
of compactly supported continuous tests $f_l$ on $\mathbb R\times G$,
indexed by lists of Hecke letters. For a place $w$ the normalized trace
acts by the sum of the translations $(r_w,a_w)$ and $(-r_w,b_w)$.
The determinant acts by $(0,a_w b_w)$ and its inverse by
$(0,(a_w b_w)^{-1})$. This describes the form of action needed for an
application to the split torus quotient. The identities are hypotheses.

At character $\chi$ and real frequency $s$, `splitCylinderPair` gives
$$
  (\chi(a_w)e^{2\pi i r_ws},\ \chi(b_w)e^{-2\pi i r_ws}).
$$
The pair varies on a `UnitaryLine` when $r_w\ne 0$. Its determinant is
$\chi(a_w b_w)$. Applying `splitCylinderFourierMap` to the three identities
therefore gives scalar recurrences. `tameScale_mul_of_letters` iterates
the trace recurrence and the appropriate determinant recurrence for
each signed exponent, then inducts over the mixed word. This proves
`SplitCylinderAction.fourier` with the normalization `tameScale`.

For a fixed test $g$, `SplitCylinderAction.lineTrace` gives `LineTrace`
for the normalized integral of $f_{\mathrm{tameLetters}(l)}\overline g$
against Lebesgue measure times compact Haar probability. The densities are
$\widehat f_{[]}(\chi,s)\overline{\widehat g(\chi,s)}$, independent of
$l$. Their integrability, absolute summability and the identity itself
follow from the mixed Parseval results in `KPRankTwoCylinderParseval`.

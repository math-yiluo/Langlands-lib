# Opposition on the signed vector axes in type D

`realEllipticAxes` proves `RealEllipticAxesStatement`, the Weyl group calculation for the real elliptic comparison in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1. Let $m>0$ and let $p$ be the final permutation of a word of simple reflections taking every positive coroot to a negative coroot. The proof identifies $p$ by composing it with an explicit involution.

The indices `some i` label the $m$ ordinary pairs of axes, and `none` labels the pair of grade zero. Select all ordinary pairs and include `none` exactly when $m$ is odd. The selected set $S$ thus has even cardinality. The lemma `exchange_pairs` constructs a permutation $w$ that exchanges the two axes in each selected pair and fixes the others. Induction on $S$ adds one transposition at each insertion, so the sign is $(-1)^{|S|}=1$. This permutation commutes with exchange of opposite axes. It negates every grade, since only axes of grade zero can be fixed.

By `EllipticAxes.perm_swap` and `EllipticAxes.sign_perm`, the product $wp$ also commutes with exchange of opposite axes and has sign $+1$. For each positive coroot $a$, `EllipticAxes.reverses` gives

$$
  \operatorname{grade}(p(\operatorname{col} a))
  < \operatorname{grade}(p(\operatorname{row} a)).
$$

Applying $w$ reverses the inequality. In particular $wp$ preserves the grade order on each simple edge. `EllipticPosition.fixed_ordinary` then fixes all the positive ordinary axes. Its argument uses the two edges of the fork to force the last ordinary image to have positive grade. The remaining simple edges force the $m$ ordinary image grades to decrease strictly, so they must be $m,m-1,\ldots,1$ in order.

`EllipticPosition.EvenSigned.fixed` now gives $wp=1$. Indeed the opposite ordinary axes are fixed as well, and a lone exchange of the two remaining axes would have negative sign. Since $w^2=1$, cancellation gives $p=w$. This proves the asserted images, including the parity rule for `none`.

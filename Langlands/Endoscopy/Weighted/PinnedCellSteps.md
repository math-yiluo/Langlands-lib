# Positive transitions in a pinned cell

This is a local calculation for the integral representative problem in the order-one case of Halleck-Dubé, Lemma 16.20 (pp. 158–159). It works over a field with invertible Weyl order and invertible pinning coefficients. No valuation is required.

`PinnedTransition.PositiveLift r z Y u` says that the positive unipotent point $u$ takes $H_z+f$ to $Y$, where $f$ is the lowering vector. Attaching a common negative factor taking $H_z$ to $H_z+f$ and using uniqueness of normalized lifts proves uniqueness of $u$.

For a simple reflection at $a$, write $t$ for the root value at $z$. The new positive factor is $u x_a(t)$. The proof factors the old negative lift with leading term $x_{-a}(t^{-1})$. The rank-one identity moves the simple Weyl step past that term, and the conjugated remainder is still negative. The resulting normalized product agrees with a lift obtained from Weyl invariance of the shifted cell. Opposite radicals have trivial intersection, so their positive factors agree.

Induction by appending a simple reflection now puts $u^{-1}u'$ in any subgroup $J$ containing the simple positive root elements at all root values of $z$. Each new parameter is a permuted root value. For a fixed target in a `KostantChart`, assume that the Galois action carries shifted vectors to the corresponding shifted vectors. Then $g=u^{-1}$ translates the target back to the shifted source, all $g\sigma(g)^{-1}$ belong to $J$ in chart coordinates, and any automorphism fixing the Cartan vector fixes $g$. The last assertion uses uniqueness at the same source.

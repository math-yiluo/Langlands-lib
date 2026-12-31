# A common twisted denominator and the signed numerator

Write $a_i$ for the ordinary circle coordinates, $q_i=a_i+a_i^{-1}$ and $s_i=a_i-a_i^{-1}$. The common denominator is

$$D(u)=\prod_{i<j}(q_i-q_j)\prod_i s_i.$$

`twistedDenominator_eq` multiplies `EllipticDenominator.product` by the character with weights $m-i$ on the ordinary planes and zero on the distinguished plane. Indeed each pair beginning at $i$ uses one factor $a_i$ by `Cartan.pair`, and the long factor uses one more by `Cartan.long`. The proof rewrites the increasing pairs as iterated products over strict upper intervals and counts those factors.

`twistedDenominator_pull` shows that the pullback by a signed order $w$ multiplies $D$ by `twistedOrientation w`. Inversion fixes $q_i$ and changes the sign of $s_i$. The alternating product of differences contributes the permutation sign by `Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod`.

For strictly decreasing positive integral weights $k$ and simple compact coordinates, `characterTerm_mul_twistedDenominator` clears the denominator in one term of `EllipticSliced.characterTerm` at the shifted weight. The factor just counted restores the original weight by `ellipticCharacter_restore`. Cancellation is valid by `product_pull_ne_zero`. The remaining multiplier is the reciprocal orientation.

Summing over all signed orders pulling the plane signs $t$ back to $y$ gives `twistedEntry_mul_twistedDenominator`. The product of the twisted entry with $D$ is `twistedNumerator t k u y` times the common sign $(-1)^{\mathrm{halfDim}(m)}$. The numerator itself is defined at every compact tuple. The sum and its orientation concern the signed orders in the elliptic formula, without any assertion that all these orders lie in the real Weyl group.

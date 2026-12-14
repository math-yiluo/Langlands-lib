# Initial period-compatible comparison

This is a linear algebra step for the virtual reference. For fields $J\subseteq L$ over the rationals, `translated` sends $x$ to the coefficient extension of $xw$ for a unit $w$ in $J\otimes_{\mathbf Q} A$. Its scalar extension is an isomorphism by cancellation of the intermediate base change after the invertible right translation.

`Comparison.initial` composes this map with a given bimodule identification over $L$. Right translation commutes with the left action. The intertwining of right multiplication by $g$ with pullback by $\pi$, together with $\Phi^r(x)wg=xw$, proves the period condition on the composite. Thus the comparison space contains a map whose scalar extension is bijective. Frobenius invariance of this particular map is not required.

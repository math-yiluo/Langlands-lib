# Descent to the regular field

`virtualRegularFieldNorm` proves `VirtualRegularFieldNormStatement`.
First forget the multiplier and descend conjugacy of units from the
algebraic closure to $J$ by the scalar extension argument in
`HarrisKottwitzStableLocalUnits`. Thus the ordered norm of $\delta$
is $x(1\otimes g)x^{-1}$ for an invertible $x$ over $J$.

Set $b=x^{-1}\delta\sigma(x)$. The ordered product of $i$ translates
of $b$ equals the ordered product for $\delta$ multiplied on the left
by $x^{-1}$ and on the right by $\sigma^i(x)$. At $i=r$ the result is
$1\otimes g$. Comparing the first-factor and last-factor expansions
at $r+1$ shows that $b$ commutes with $1\otimes g$.

Regularity in the division algebra expresses every rational element
commuting with $g$ as a polynomial in $g$ over $K$, so the rational
centralizer is $M$. By `baseChangeElementCentralizer` the centralizer
after extension is the image of $J\otimes_{\mathbb Q}M$. Lift $b$ to
this tensor product. The inclusion commutes with coefficient changes
and is injective, so the lifted element satisfies the same norm equation.

# Leading coefficients in a tame coordinate field

Let $K$ be a field and $L$ a finite extension of $K((t))$ with the
compatible $K[[t]]$-algebra structure. Fix `TameLaurent.Coordinates` $c$
identifying $L$ with $K((u))$ and the integral closure of $K[[t]]$ with
$K[[u]]$. On $L^\times$, `tameOrder c` records the least exponent in
multiplicative notation for $\mathbb Z$, and `tameLeading c` records its
coefficient in $K^\times$. Both are homomorphisms by multiplication of
Laurent series.

`TameLeadingStatement` gives the values $(1,1)$ on the chosen parameter
`tameParameter c` and $(0,a)$ on `tameConstant K L a` for $a\in K^\times$,
writing orders additively. Order zero cuts out exactly the image of
`integralUnit K L`, the inclusion of units of the integral closure. Here
the leading coefficient is `tameResidue c`, the constant term in $K[[u]]$.

For a generator $\sigma$ as in `TameLaurent.IsGenerator` with
$\sigma(u)=\zeta u$, the statement also gives the parameter identity on
units and invariance of constants. For $x\in L^\times$ with order $v$ and
leading coefficient $a$, the order and leading coefficient of $\sigma(x)$
are $v$ and $\zeta^v a$. This follows by separating a power of $u$ from an
integral unit and using the action on integral coefficients. These formulas
supply the equivariance laws for the cyclic lattice calculation in the
local torus quotient.

# The norm criterion over geometric function fields

Let $k$ be algebraically closed, put $K=k(X)$, let $E/K$ be finite and
let $L/E$ be finite Galois. `functionField_norm_surjective` proves that
the norm $L^\times\to E^\times$ is surjective. Applying this to successive
extensions gives `functionField_dimensionLEOne`, the property
`HasDimensionLEOne` for every finite extension of $K$. This is the norm
criterion used to obtain sections of torus torsors. The proof derives it
from the dimension estimate for simultaneous forms in `FunctionFieldForms`.

For a $K$-linear substitution $F:K^S\to L$ and a $K$-linear functional
$\varphi:L\to K$, `normCoefficients` assigns to a map
$w:\operatorname{Gal}(L/E)\to S$ the coefficient
$$
 \varphi\left(\prod_g g(F(e_{w(g)}))\right).
$$
Here $e_i$ is the $i$th coordinate vector. Expanding the product of the
conjugates of $F(x)$ shows that the resulting `tensorForm` evaluates to
$\varphi(N_{L/E}(F(x)))$, using the inclusion of $E$ into $L$.
`norm_difference_form` chooses a $K$-linear retraction from $L$ to $E$
to extend functionals on $E$. Subtracting coefficient arrays now
represents any linear coordinate of $N(F(x))-aN(G(x))$ for a second
linear substitution $G$ and $a\in E$.

Fix $a\in E^\times$. Choose $K$-coordinates on $L\times K$ and take as
$F,G$ the two projections, with the second followed by the inclusion
into $L$. Write $d=[E:K]$ and $n=[L:E]$. Vanishing of the $d$ coordinates
of this difference gives $d$ forms of degree $n$ in $dn+1$ variables.
By `tensorForm.rational_zero` they have a nonzero common solution.
If its second projection vanished, the norm of the first would be zero
and both would vanish. Hence the second projection is nonzero, and the
norm equation forces the first to be nonzero as well. Their quotient
has norm $a$.

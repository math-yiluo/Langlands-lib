# The field sign at a real place

For an extension of number fields $L/K$, let $a,d\in L^\times$ and
$R\in K^\times$. Write $s(x)$ for `kpTraceRealSign`, the unit of
$\mathbb Z$ equal to $-1$ for $x<0$ and $1$ otherwise. The value at zero
makes the function total. All its arguments in the real-place formula
are images of units under field embeddings.

At a real place $v$ of $K$, `kpTraceFieldSign_real` gives
$$
  \operatorname{kpTraceFieldSign}(a,d,R;v)
   =\left(\prod_{\substack{w\mid v,\ w\ \mathrm{real}\\w(a)<0}}
           s(w(d))\right)s(v(R)).
$$
Here $w(x)$ and $v(x)$ denote the **signed** images under the real
embeddings. In Lean these are the real parts of the chosen complex
embeddings.

This is a specialization of the extension-field correction in
`KPTraceStarReciprocity`. First `kpTraceQuadraticSign_real` carries the
real Hilbert symbol back to integer units using the order-two sign
isomorphism of `KPTraceQuadraticProduct`. By
`coe_infiniteHilbertSymbol_of_isReal`, the value is negative exactly
when both inputs are negative. The fibre over $v$ is the finite set of
infinite places of $L$ restricting to $v$. Its complex factors are one,
and the real factors with positive first argument are one as well.
The base-field factor uses first argument $-1$ and gives $s(v(R))$.

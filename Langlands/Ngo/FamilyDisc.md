# A coordinate disc over an affine family

Let $X$ be a scheme over a field $k$, let $K/k$ be a field extension and
let $\delta$ be a `Hitchin.FormalDisc` over $K$. For a commutative
$k$-algebra $R$, the module constructs
$$
  \operatorname{Spec}((K\otimes_k R)[[t]]) \longrightarrow
  \operatorname{Spec}(R)\times_{\operatorname{Spec}(k)} X .
$$
Here `coeff K R` is $K\otimes_k R$ as a $K$-algebra. Using
`GroupScheme.Loop.discSpec` on this algebra puts the power series
construction after the extension of coefficients. This is the family
version of evaluating a curve section on a coordinate disc.

The construction is internal to the coordinate and loop descriptions.
`toFamily` pairs the map from the constants $R$ in the power series ring
with the map to $X$ obtained by extending coefficients of $\delta$.
The maps agree over $k$ by the tensor product relations. For a morphism
of test algebras, `toFamily_naturality` checks commutativity after each
projection, using the coefficient map on constants and the structure
map to the original disc. Finally `zero_toCurve` identifies the map to
$X$ at $t=0$ with the extension of the centre of $\delta$, by taking the
zeroth coefficient.

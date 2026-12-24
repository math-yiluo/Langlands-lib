# Correcting the logarithmic derivative

Write $F_j$ for `ContractedAdNilpotence.principalFiltration` and $M$ for
the maximum root height, taken as zero when there are no roots.
The condition `Raises` on an endomorphism polynomial $A$ requires
$A_i F_j\subseteq F_{j+i}$. Coefficient convolution preserves this
condition and $F_{-M}=\mathfrak g$, $F_{M+1}=0$ imply $\deg A\le 2M$.

`Realized` records a polynomial curve starting at the identity with adjoint
action $A$ on field points, `Raises A`, and an equation $A'=LA$ with
$L_i\in\operatorname{ad}(F_{i+1})$. The identity curve gives $A=1,L=0$.
For a constant $w$ put $P_i=\operatorname{ad}(A_i w)$. The equality
$A\operatorname{ad}(w)=PA$ follows by evaluating at each field point,
using `Lie.adjoint_lie` and comparing polynomials over the infinite field.

The key step `Realized.append` appends a polynomial curve through the
identity whose adjoint action $B$ satisfies `Raises` and
$B'=T^n\operatorname{ad}(w)B$ for $w\in F_{n+1}$. The product rule gives
$(AB)'=(L+T^n P)AB$. The new coefficient at index $n$ is
$L_n+\operatorname{ad}(w)$ because $A_0=1$. Lower coefficients are unchanged.
For each $i\ge 0$, $A_i w$ has filtration at least $n+i+1$, giving the
required condition at index $n+i$. Products of curves are represented by
products of their points over the polynomial ring.

This calculation derives the correction procedure for `AssociatedExponential`
from the principal filtration and bracket compatibility of the adjoint action.

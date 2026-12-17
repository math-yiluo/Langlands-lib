# Pulling the regular centralizer back to the pointed family

`pointedCentralizerComparison` proves
[`PointedCentralizerComparisonStatement`](PointedCentralizerComparison.md).
In *Le lemme fondamental pour les algèbres de Lie*, Ngô defines the
centralizer by pullback in §4.3.1 (p. 58), restricts the Picard stacks to
the pointed base in §5.5 (pp. 98–99), and varies the mark in §6.1 (p. 104).
The theorem derives the compatibility of the underlying centralizers from
the pullback description. It allows different ground schemes for the two
families.

## The comparison of families

Write $F(U)=U\times_B X$ and $F_0(V)=V\times_{B_0} X_0$. Let $j:S\to A$
forget the lift on the pointed space and $i_0:D\to A_0$ include the original
generically regular open. By `Scheme.homOfLE_ι`, forgetting to the regular
open and then including it in $A$ gives $j$. The compatibility of $r$ with
$s$ therefore gives $i_0\circ g=s\circ j$.

Paste `family_isPullback` for $j$ with the given cartesian square for $t$.
The resulting rectangle has top map $t\circ F(j)$ and bottom map
$i_0\circ g$. Its factorization through the family over $D$ is

$$
\begin{array}{ccccc}
F(S) &\xrightarrow{u}& F_0(D) &\xrightarrow{F_0(i_0)}& F_0(A_0) \\
\downarrow && \downarrow && \downarrow \\
S &\xrightarrow{g}& D &\xrightarrow{i_0}& A_0 .
\end{array}
$$

The right square is cartesian by `family_isPullback` for $i_0$.
Its `exists_lift` gives $u$ with the prescribed composite to $F_0(A_0)$
and projection to $D$. Now `IsPullback.of_right` shows that the left square
is cartesian. Any other comparison has these same two composites, so
`IsPullback.hom_ext` proves uniqueness of $u$.

## The centralizer isomorphism

The restricted parameters are $c=a\circ F(j)$ and $c_0=a_0\circ F_0(i_0)$.
The original equality $p\circ a=a_0\circ t$ and the first lift equation give
$p\circ c=c_0\circ u$. Pulling back the supplied isomorphism $J\cong p^*J_0$
along $c$ and applying `CommGroupScheme.baseChangeCompAlong` twice gives

$$
c^*J \cong c^*p^*J_0 \cong (p\circ c)^*J_0 \cong u^*c_0^*J_0.
$$

The middle step uses the inverse composition isomorphism. The last step
uses the equality of the parameter composites. Since `centralizer` is base
change along the parameter, this supplies the required existence of an
isomorphism of commutative group schemes.

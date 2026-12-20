# Relative normal spaces and selections of roots

`ChamberWeight.normalSpan` proves `NormalSpanStatement`, the geometric
part of [the intermediate Levi formula](LeviWeight.md). It explains why
one can index projected volumes from the segment expansion by Levi spaces.

Let $U$ be the span of the projections $x_i$ to $a$ of the roots $\alpha_i$
with $i\in s$. Write $N(V)=a\cap V^\perp$. Since $U\subseteq a$,
`normal_normal` gives $N(N(U))=U$ by taking the orthogonal complement
twice inside $a$. It remains to show that $L=N(U)$ is a Levi space.

Choose $p$ regular in $L$ by `GMFamily.exists_regular`. Every root vanishing
at $p$ then restricts to zero on $L$. Thus $L$ is contained in the common
kernel `leviSpaceOf R p` of those roots. Conversely this kernel lies in $a$
because $p\in a$ and $a$ is a Levi space. On $a$, pairing with $x_i$ equals
pairing with $\alpha_i$. Each selected root therefore vanishes at $p$,
so the kernel is perpendicular to all the $x_i$ and lies in $L$.
This proves equality. Any other intermediate Levi space $M$ with
$N(M)=U$ must equal $N(U)$ by the same double complement identity.
The proof permits repetitions, zero projections and the empty selection.

For any $L\subseteq a$, intersecting $N(N(L))=L$ with the perpendicular
to the common central space gives `relativeSpace_inf_normal_orthogonal`,
\[
  \operatorname{relativeSpace}(R,a)\cap N(L)^\perp
     =\operatorname{relativeSpace}(R,L).
\]
Consequently the subspace in the last factor of `piece` depends on the
selection only through its intermediate Levi.

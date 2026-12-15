# The signed twist and the standard Whittaker character

The coefficient and sign conventions come from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §1.1 (trace character) and §1.4, p. 18 (the involution). The calculations below derive their compatibility on the upper unipotent subgroup of the general linear group.

For a field extension $E/F$ and an involutive $F$-automorphism $\sigma$, `upperTwist` restricts `glTwist` to the upper unitriangular group. In zero-based indices of size $d$, write $r(i)=d-1-i$. Multiplying by the signed antidiagonal and its transpose picks out a single summand twice, giving
\[
 \theta(g)_{ij}=(-1)^i(-1)^j\sigma((g^{-1})_{r(j),r(i)}).
\]
This preserves the triangular zeros and diagonal ones. For $d=n+1$, `upperTwist_adjacentUnit` evaluates the entire matrix on a simple root element. Inversion replaces $x$ by $-x$, and the signs on two adjacent indices multiply to $-1$. Hence $1+x e_{i,i+1}$ goes to $1+\sigma(x)e_{n-1-i,n-i}$.

For general upper unitriangular $g$, inversion likewise negates the adjacent entries. Reindexing by reversal shows that the adjacent sum changes by $\sigma$. The all-ranks `Whittaker.entrywiseCharacter` is therefore fixed for every invariant additive character, with dimension zero handled separately. For a finite separable extension with the module topology over a topological field, `standardCharacter_trace_upperTwist` applies invariance of algebra trace to the pullback of a nontrivial unitary additive character of $F$. It gives equality of the bundled standard Whittaker character values in positive dimension. These are group calculations and do not construct an intertwiner on a representation.

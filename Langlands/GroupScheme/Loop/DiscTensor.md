# Truncated discs over a coefficient algebra

For a field $K$ and a commutative $K$-algebra $A$, put
$B_n=K[[t]]/(t^n)$. The calculation in `DiscTensor` is the algebra
underlying the use of Weil restriction for finite jets of positive loops.
`equiv` gives an isomorphism
$$ B_n\otimes_K A \simeq A[[t]]/(t^n) $$
over $K[[t]]$. No finiteness or reducedness of $A$ is used.

Coefficients indexed by `Fin n` descend to the quotient, where they detect
equality by divisibility by $t^n$. They give an expansion in powers of $t$,
which also proves module finiteness over the coefficient ring. The forward
map of the isomorphism extends coefficients on the first factor and embeds
constants on the second. Its inverse sends a class with coefficients $a_i$
to the sum of $t^i\otimes a_i$. The inverse laws follow from the expansions,
using tensor induction on the tensor side. `truncate` transports the ordinary
quotient projection by this inverse. Its formula proves naturality under
changes of $A$, and its kernel is $(t^n)$.

For positive $n$, completeness for $(t^n)$ follows from completeness for
$(t)$ by comparing the two filtrations. A Cauchy sequence for the former
has a limit for the latter. Comparing its term of index $m$ with that of
index $nm$ gives convergence to that same limit modulo $t^{nm}$.

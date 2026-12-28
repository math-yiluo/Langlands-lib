# Recovering weight transport from toral Lie vectors

For the character lattice $M=D.X$ and a field $L$, `toralRepresentation`
sends an integral automorphism $w$ to the $L$-linear map on
$\operatorname{Hom}_{\mathbb Z}(M,L)$ given by $X\mapsto X\circ w^{-1}$.
This is the linear action underlying `weylPoint`. The construction uses
`LinearEquiv.congrLeft`, with inverse precomposition so that it respects
multiplication in the automorphism group.

## Faithfulness on finite subgroups

`toralRepresentation_injective` proves that the representation restricted
to any finite subgroup $H$ is injective when $p=\operatorname{char}(L)$
is at least three.

Suppose $w\in H$ acts trivially. Evaluating $X\circ w^{-1}=X$ at $w\chi$
shows that $X(w\chi-\chi)=0$ for every toral Lie vector $X$. Choose an
integral basis of $M$ and compose each coordinate functional with
$\mathbb Z\to L$. All coordinates of $w\chi-\chi$ are therefore divisible
by $p$. Taking their quotients together gives $w\chi=\chi+p\psi$ with
$\psi\in M$.

The additive automorphism defined by $w$ has finite order, as seen by
mapping $H$ to the permutation group of $M$. Also $M$ is free of finite
rank over $\mathbb Z$, so its only torsion element is zero. The congruence
just proved allows `FiniteOrderCongruence.finiteOrderCongruenceDetection`
to be applied with modulus $p$. It gives $w=1$, proving injectivity.

## Application to a realized chart

`Transport.weight_eq_of_toral` takes two tame operators $\tau_1,\tau_2$
and writes $w_j=t.\mathrm{weight}(\tau_j)$. Its hypothesis on the toral
vectors over $\bar k$ is
\[
  X(w_1^{-1} w_2\chi)=X(\chi) \qquad\text{for every } X,\chi.
\]
Substituting $w_2^{-1}\chi$ gives equality of the two toral actions.
By `weightImageStatement`, realization of $t$ by a chart places both
weights in a common finite subgroup. If $M$ has positive rank, the rank
bound and `WaldspurgerGood` give
$3\leq N+2\leq\operatorname{char}(k)=\operatorname{char}(\bar k)$.
Faithfulness gives $w_1=w_2$. In rank zero, $M$ is trivial and the same
conclusion holds directly.

# The squaring map and the discriminant in simply connected type A₁

`Langlands.Ngo.toralRankOne` proves
[`ToralRankOneStatement`](ToralRankOne.md). The quotient by Weyl invariants
comes from §1.1 of Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), pp. 8–9. The proof of Lemma 1.10.1 on
p. 20 reduces the reducedness assertion to a calculation in semisimple rank
one. This module gives that calculation for the simply connected datum
`AOne.datum` over any field $k$ with $2\ne 0$.

## Coordinates and the action

Let $A$ be `toralAlgebra k ℤ`, let $B$ be its Weyl invariant subalgebra,
and put $x=\mathrm{toralLinear}(1)$. The form associated with $n\in\mathbb Z$
is $nx$ by additivity in the tensor product and in the symmetric algebra.
Evaluation $k[X]\to A$ at $x$ is bijective. Its inverse comes from the
linear map $k\otimes_{\mathbb Z}\mathbb Z\to k[X]$ sending $a\otimes n$
to $naX$, extended by `SymmetricAlgebra.lift`. The composites fix $X$ and
every character form respectively, so `toralAlgHom_ext` gives the identity
on $A$.

Each Weyl element sends the root $2$ to $2$ or $-2$. By additivity on
$\mathbb Z$ it sends $1$ to $1$ or $-1$, so $s=x^2$ belongs to $B$.
The reflection at the root indexed by `true` sends $1$ to $-1$, hence
sends $x$ to $-x$.

## Decomposition and invariant ring

Polynomial induction gives $f=p(s)+q(s)x$ for every $f\in A$. Constants
have zero second coefficient and addition acts componentwise. In the
monomial step, multiplication by $x$ sends the polynomial pair $(p,q)$
to $(qX,p)$.

Suppose $a+bx=c+dx$ with $a,b,c,d\in B$. Adding the reflected equation
gives $2a=2c$. The polynomial presentation makes $A$ a domain in which
$2$ and $x$ are nonzero. Cancelling $2$ and then $x$ gives $a=c$ and
$b=d$. In particular, for $f\in B$ the pair above agrees with $(f,0)$,
so evaluation at $s$ surjects onto $B$. It is injective because after
inclusion into $A$ it is the composite of `Polynomial.expand k 2`
(substitution of $X^2$ for $X$) and evaluation at $x$, both injective.
This gives the equivalence $e:k[X]\simeq B$ with $e(X)=s$.

## The discriminant ideal

By `rootDiscriminant_val` the two factors are $2x$ and $-2x$, giving
$-4e(X)$ in $B$. The scalar $-4$ is a unit since $2\ne 0$ in $k$.
Thus the discriminant generates $(e(X))$, a prime ideal since $X$ is
prime in $k[X]$ and $e$ preserves prime elements. This computation takes
place on the quotient line. Pullback to $A$ gives the ideal $(x^2)$.

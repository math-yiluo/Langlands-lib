# Base change of finite group invariants

`Langlands.LinearAlgebra.invariantsBaseChange` proves
`Langlands.LinearAlgebra.InvariantsBaseChangeStatement`. Let $G$ be a finite
group of order $n$ invertible in a commutative ring $R$, and let $S$ be any
commutative $R$-algebra. Suppose $G$ acts on $M$ over $R$ by $\rho$ and
on $N$ over $S$ by $\sigma$. Given an $S$-linear equivalence
$e:S\otimes_R M\to N$ intertwining the actions on pure tensors, the induced
equivalence $f:S\otimes_R M^G\to N^G$ satisfies
$$
  f(s\otimes m)=e(s\otimes m) \quad\text{in } N
  \qquad (s\in S,\ m\in M^G).
$$

Let $i$ be the scalar extension of the inclusion $M^G\hookrightarrow M$.
Equivariance on pure tensors and additivity show that $e\circ i$ takes
values in $N^G$. Restricting its codomain defines the linear map $f$ and
gives the displayed formula by construction.

To prove injectivity without assuming flatness, use the unnormalized sum
$p(m)=\sum_{g\in G}\rho(g)m$. Left multiplication permutes the summands,
so $p$ takes values in $M^G$. For $m\in M^G$ the sum is $nm$. It follows
first on pure tensors and then by additivity that
$(S\otimes_R p)(i(x))=nx$ for every $x\in S\otimes_R M^G$.
The image of $n$ in $S$ is a unit, so cancellation gives injectivity of
$i$ and hence of $f$.

For surjectivity, tensor induction and equivariance give
$$
  f((S\otimes_R p)(x))=\sum_{g\in G}\sigma(g)e(x)
  \quad\text{in }N \qquad (x\in S\otimes_R M).
$$
Given $y\in N^G$, write $y=nz$ in $N^G$ using invertibility. Take
$x=e^{-1}(z)$. Every summand is $z$, so $(S\otimes_R p)(x)$ maps to $y$.
`LinearEquiv.ofBijective` keeps $f$ as the forward map of the equivalence.

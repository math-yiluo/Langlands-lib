# Counting quotients from models of the local action

`SpringerModelQuotientStatement` gives a sufficient condition for the
stabilizer and lattice quotient hypotheses of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §8.1, Hypothesis 8.1.9 (p. 138). It uses the
local component lattice of §3.4, Proposition 3.4.1 (p. 43).

Let $K$ be an algebraic closure of the finite field $k$. Fix a Springer
comparison in good characteristic and a generically regular parameter on
the disc over $K$. Suppose a functor over $k$ has a presentation $N$ by
projective stages and a scheme $U$ representing the union of their
reductions. On restriction to $K$-algebras assume an isomorphism of this
functor with the geometric affine Springer fibre. It gives a map
$z$ from $U(K)$ to the Springer points by evaluating the inclusion of
the reduction and then applying the isomorphism.

Let a locally finite type commutative group scheme $J$ over $k$ act on
$U$. Assume a homomorphism $\rho$ from the geometric local Picard functor
to the points of $J_K$, natural on reduced $K$-algebras and surjective
on $K$-points. Require $z$ to intertwine translation through $\rho$
with the local Picard action on Springer points.

Then $z$ and $\rho$ on $K$-points are bijective. The geometric component
group of $J$ is finitely generated, geometric stabilizers are quasi-compact,
and the action has finite type lattice quotients. There is a discrete
subgroup representing a Frobenius-stable component lattice whose orbit
quotient of $U$ is a proper reduced scheme over $k$. The quotient map
is étale and surjective.

The reduction comparison comes from `SpringerReductionBaseChangeStatement`.
The regular orbit detects the kernel of $\rho$. For the lattice provided
by `PicardComponentLiftStatement`, the comparison on reduced algebras
supplies the finite index required by `SpringerStableQuotientStatement`
via `PicardModelIndexStatement`. Existence of the models and the two
comparisons remains a hypothesis. The conclusion about the quotient
scheme is properness.

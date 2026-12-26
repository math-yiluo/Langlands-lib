# Infinitely many fixed classical flags

The proof of Proposition 3.7.1 of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, pp. 46–47, uses positive-dimensional fibres of the
projection from fixed affine flags at nonregular points. This criterion
relates the extension of fields in
[`MovingBorel`](SpringerMovingFlag.md) to infinitude at the residue
field. It is derived from finite type geometry and applies pointwise,
without a regularity or characteristic assumption.

Let $k\to K\to R$ be field extensions, with $R$ algebraically closed.
Fix a split pinned affine group $G$ over $k$ with positive Borel $B$,
an action $b$ of $G$ on its Lie algebra scheme, and a Lie algebra
point $x$ over $R$. For this action the test on a representative $g$
is $b(g^{-1},x)\in\operatorname{Lie}(B)$. For the adjoint action this
means that the flag $gB$ is in the classical Springer fibre of $x$.

`SpringerFlagInfinitudeStatement` says that the following are equivalent.

* For some algebraically closed extension $R\to\Omega$ over $K$ there
  is a representative $z$ passing the test over $\Omega$ such that
  $zB$ has no representative in $G(R)$.
* For every finite subset $F\subseteq G(R)$ there is a representative
  $g\in G(R)$ passing the test with $g\notin tB(R)$ for each $t\in F$.

The second condition concerns the cosets met by representatives passing
the test. This formulation also makes sense for actions where the test
depends on the representative. Infinitude for all nonregular Lie elements
in the adjoint case is a separate assertion.

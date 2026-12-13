# Transport of spherical factors along a Weyl product

The module derives the single-step recursion for the product `RootData.c` of
`SimilitudePrincipalSeries` from the axioms of `RootData`. Write $x i = j$ when
pulling the root at $i$ back by $x^{-1}$ gives the root at $j$ (`MapsRoot`).

* For a finite Weyl group, conjugating the reflection at $j$ by $x^{-1}$
  produces a reflection for $i$. By `coroot_unique` in `PrincipalSeriesRootIdentification`,
  its coroot must be the one for $i$. Equivariance of valuation and triviality on
  the valuation kernel then give $z_j(x\chi)=z_i(\chi)$ for a representative of $x$.
* A strictly positive lattice point detects inversions by the sign of the
  transported root. Suppose $s$ has inversion set $\{j\}$. Among the roots
  transported by $x$ to positive roots, only $i$ changes sign under the further
  action of $s$. No root transported to a negative root goes to $-j$, since
  pulling back again would identify a positive root with $-i$. Thus the inversion
  set of $sx$ is obtained by adjoining the fresh index $i$ to that of $x$.
* Consequently convergence at $sx$ amounts to convergence at $x$ and the single
  inequality $|z_j(x\chi)|<1$. If $i$ and $j$ have equal rank-one kind, the
  product at $sx$ is the product at $x$ times the factor at $j$ for $x\chi$.
  The product identity itself needs no convergence assumption.

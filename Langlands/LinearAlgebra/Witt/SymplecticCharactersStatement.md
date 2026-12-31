# Symplectic characters and the exceptional plane

`SymplecticCharacters` states a group-theoretic input to Fintzen–Kaletha, arXiv:2611.31396v1, Lemma A.8.6(1) on p. 93 and the proofs of Lemmas A.8.10 and A.8.11 on pp. 94–95. It combines the perfectness argument behind uniqueness with the detection of nontrivial twists on the pointwise stabilizer of a Lagrangian. The arbitrary abelian target and the exponent bound are a strengthening for use with extension kernels. In the exceptional group the bound is suggested by generation by transvections of order three.

For a field $k$ with $2$ invertible and a finite-dimensional symplectic $k$-space $(V,\eta)$ in the same universe, let $\chi$ be a nontrivial homomorphism from the group of linear isometries to an abelian group in any universe. The assertion is that

* $\dim_k V=2$ and $|k|=3$,
* $\chi(g)^3=1$ for every $g$, and
* for every Lagrangian $L$ there is a $g$ fixing each vector in $L$ with $\chi(g)\ne 1$.

The assertion imposes no finiteness assumption on $k$. The test `Nat.card k = 3` excludes infinite fields since `Nat.card` is zero there. The last clause uses the full pointwise stabilizer, the group $U(k)$ of A.8.10. The statement does not assert existence of a nontrivial character with any particular target.

The module states this result and proves two implications from it. Outside the exceptional plane the first clause contradicts nontriviality. For targets with trivial kernel of cubing, the second clause forces every value to be one even on the exceptional plane.

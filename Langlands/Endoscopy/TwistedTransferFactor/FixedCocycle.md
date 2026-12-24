# Descent of cocycles to a fixed torus

`FixedCocycleStatement` characterizes when a locally constant torus cocycle descends to a given model of the fixed torus. It gives uniqueness of the lifted cocycle, identifies the image of its cohomology class and characterizes equality of two lifted classes by a boundary with a fixed witness.

## The coefficient change

Let $K/F$ be a field extension and $\Gamma=\mathrm{Aut}(K/F)$. Let $T$ be an $F$-torus with an $F$-automorphism $\theta$. A `FixedTorus.Model` uses another $F$-torus $S$ and an $F$-homomorphism $i:S\to T$ identifying $S(K)$ with $T(K)^\theta$. This is a condition on points at the given field. In the application $K$ is an algebraic closure and $S=T^\theta$.

For a locally constant cocycle $z$ of $\Gamma$ in $T(K)$, pointwise invariance under $\theta$ is equivalent to existence of a unique cocycle $w$ in $S(K)$ satisfying $i(w_\sigma)=z_\sigma$. Any such lift is locally constant and $i_*[w]=[z]$. For another lifted cocycle $w'$ with image $z'$, equality $[w]=[w']$ holds exactly when
$$
z'_\sigma=t^{-1}z_\sigma\sigma(t)\qquad(\sigma\in\Gamma)
$$
for some $t\in T(K)^\theta$. This last condition is `FixedBoundary`.

## Origin

This isolates the change of coefficients in the construction of the twisted splitting invariant. The requirement on the boundary witness explains why independence in the ordinary torus alone would be insufficient. The statement does not construct the fixed torus or prove fixedness of the Langlands–Shelstad cocycle.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §2.2 p. 5 Proposition 2.2.3 and its proof, on the class in the fixed subtorus and independence under fixed changes.

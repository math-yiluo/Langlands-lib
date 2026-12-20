# Character limits and the strict exponential radius for tori

`torusExponential` proves `TorusExponentialStatement` from
[TorusExponential](TorusExponential.md). The torus $T$ over the
characteristic-zero nonarchimedean local field $F$ splits over $E$.
The proof uses `WaldspurgerGroupBound` through `localExponential`, the
exponential bijection for connected reductive groups. This applies to
$T$ by `IsTorus.isConnectedReductive_of_fieldSplitting`.

## Comparing limits

The continuous field map $F\to E$ induces the topology of $F$. Indeed,
it is an injective linear map from a finite-dimensional space over the
complete normed field $F$ to a Hausdorff topological $F$-vector space.
Continuity also carries the limit $p^n\to0$ in $F$ to $E$, so the residue
characteristic $p$ satisfies $\|p\|<1$ in the given norm.

A family of matrices over $F$ converges to a prescribed matrix precisely
when its scalar extensions converge on each vector over $E$. The reverse
implication follows by testing the coordinate vectors. In a representation
of $T$, it suffices to test vectors in the character spaces since these
span over $E$ by `iSup_characterSpace_eq_top_of_isSplitTorus`. Conversely,
`exists_weight_baseChange_of_characterSpan` realizes each character of
$T_E$ in the scalar extension of some representation over $F$. On a
nonzero weight vector a single nonzero coordinate detects convergence of
the scalars. The lemma `character_limits` combines the two implications.

On the space of weight $\chi$, the extended matrix of $g$ acts by
$\chi(g)$ and the extended differential at $X$ acts by $d\chi(X)$.
The latter identity uses the dual-number point, compatibility of tangent
matrices with base change, and `tangentMatrix_mulVec_of_mem_characterSpace`.
Applying `character_limits` to ordinary powers gives the nilpotence test
since $z^m\to0$ exactly when $\|z\|<1$. Applying it to finite sums indexed
by finite subsets of $\mathbb N$ gives the `HasSum` equivalence for the
exponential graph. Both sides use the same scalar terms $d\chi(X)^m/m!$.

## Why the inequality is strict

For $X$ topologically nilpotent, `localExponential` gives a rational point
on the graph. Thus the scalar exponential series converges at every
$z=d\chi(X)$. Write $(p^k)!=p^e m$ with $p\nmid m$. The base-$p$ digit
sum of $p^k$ is one, so Legendre's formula gives $(p-1)e+1=p^k$.
Since $\|m\|=1$, the term at this index has norm

$$
\left\|\frac{z^{p^k}}{(p^k)!}\right\|
= \|z\|\left(\frac{\|z\|^{p-1}}{\|p\|}\right)^e.
$$

For $z\ne0$, the terms eventually have norm less than $\|z\|$, forcing
$\|z\|^{p-1}<\|p\|$. At zero the inequality follows from $p>1$ and
characteristic zero. This argument works directly with the supplied norm
on $E$ and imposes no bound on its ramification index.

For $g$ topologically unipotent, the inverse direction of
`localExponential` supplies $X$ on the graph. By uniqueness of the sum
and `hasSum_root_exp`, $\chi(g)=\exp(d\chi(X))$. The identity
`norm_exp_sub_one_eq` gives $\|\chi(g)-1\|=\|d\chi(X)\|$, hence the same
strict bound and in particular $\|\chi(g)-1\|<1$.

Conversely, if all the values satisfy $\|\chi(g)-1\|<1$, the principal
unit estimate `Shimura.PrincipalUnits.tendsto_pow_pow` gives
$\chi(g)^{p^n}\to1$. Using `character_limits` for these powers gives the
matrix limits in every representation. `LocalExp.topUnipotent_of_matrix`
then gives convergence to the identity in the rational-point topology.

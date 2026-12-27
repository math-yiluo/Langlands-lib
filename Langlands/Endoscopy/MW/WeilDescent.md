# Descent of finite Weil actions

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.1.5, p. 9, the action of the Weil group obtained by
preserving a pinning extends to the Galois group. I.3.3, p. 60, uses the
same Galois action in the construction from Levi data.
`Langlands.Endoscopy.MW.WeilDescentStatement` isolates the extension
step for actions with finite image and open kernel.

For a projection $\rho:W\to\operatorname{Gal}(\overline F/F)$,
`FiniteWeilDescent ρ` says that any homomorphism $f:W\to A$ to a group
with $f(W)$ finite and $\ker(f)$ open admits a factorization
$$
 f(w)=t(\rho(w)|_K)
$$
for a finite Galois subextension $K/F$ of $\overline F/F$ and a
homomorphism $t:\operatorname{Gal}(K/F)\to A$. Thus the action extends
by inflation. Only the topology of the domain enters the open kernel
condition.

The result treats the three projections of `MW.Triplet`. They are the
projection of the integer Frobenius pullback for a characteristic-zero
nonarchimedean local field, `realWeilProjection` over the reals, and the
trivial projection from $\mathbb C^\times$ over the complex numbers.
For a pinned action obtained from the matrix normalizer the finiteness
and openness conditions are supplied by `MatrixOuterStatement` after
composition with a continuous homomorphic section.

# Inversion from products of local inducing tests

Arthur, *A stable trace formula I*, §6, pp. 83–85, (6.1)–(6.5), distinguishes the translated sums attached to global data from the local data over $F_V$ used for inversion. The spectral versions are on pp. 88–89, including (6.6). The ordinary characters are those of §3, pp. 38–39. This calculation treats finite unitary support at height zero. The branch comparison uses the semi-global descent of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.4.5(ii) and X.4.6–8, pp. 1195–1200, through `CompoundBranch`.

## Inducing tests

`PlaceInverse` fixes a finite family of local ordinary functionals $t_{v,a}$ admitting isolating tests and one distinguished label $a_v$. The rows $r_{v,j}$ evaluate stable functionals on transfers of orbital classes. In the Haar frames of the tests the transfer has to realize the specified matching sums. The local inverse coefficients satisfy

$$
\sum_j c_{v,j}r_{v,j}(f_v)=t_{v,a_v}(f_v).
$$

`PlaceInverse.ofPadic` realizes these data from a finite block of pairwise inequivalent admissible irreducible characters and an inverse on matched tests. `PadicCharacters.interpolate` supplies the isolating tests and the row indices are restricted to the finite support of the inverse.

`ProductInversion` takes one such system at each place of the ordinary Levi level. Let $R$ be a finite set of its unitary representation classes containing $\pi$ and the supports of all the selected branches. The local labels distinguish the members of $R$, and $\pi$ has labels $(a_v)_v$. The map `pure` must realize the product of the local ordinary traces as the trace of the level test, including any central projection and measure normalization.

For a tuple of rows $j$, `split` requires that on each such test the inducing expression on the regular set near zero factor into functions with limits $r_{v,j_v}(f_v)$. Uniqueness of the limit, using the closure condition of `CompoundBranch` and `inducing_limit`, yields

$$
\sum_{\rho\in R}\Delta_j(\rho)t_\rho(\mathrm{pure}(f))
=\prod_v r_{v,j_v}(f_v).
$$

## Passing to the ambient test

`recover_pure` sums this equation with coefficients $c_j=\prod_v c_{v,j_v}$. Distributing the product of finite sums recovers the ordinary inducing trace of $\pi$. For each $\rho\in R$ take the product of its local isolating tests. Every other tuple in $R$ differs at some place, where its trace vanishes. This proves `orthogonality`,

$$
\sum_j c_j\Delta_j(\rho)={\bf1}_{\rho=\pi}.
$$

No surjectivity onto the product of label sets is used. `recover` now interchanges finite sums to recover any values on $R$. In `endoscopic_eq` these values are the invariant characters on an arbitrary ambient test. Each translated sum uses its own stable branches and any principal completion as in `CompoundBranch.transferred_eq`. Consequently the linear combination defining `endoscopic` recovers the original invariant character. `CompoundBranch.product_expansion` substitutes this equality into another translated row, giving (6.6) on the indicated support.

The product and limit hypotheses concern inducing tests only. This argument establishes neither the local inverses for all places nor the required factorization, admissibility of every branch, proper stable limits or local equalities. It uses the lower terms and regular comparisons of `CompoundBranch` and its descent, with no ambient weighted inversion or global character detection assumed. It does not invoke the unpublished weighted character transfer paper.

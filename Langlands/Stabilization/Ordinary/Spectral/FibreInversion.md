# Inversion by height integration on pairs of kernels

This module derives a sufficient condition for the finite unitary inversion in Arthur, *A stable trace formula I*, §6, pp. 88–89, Local Theorems 2 and 2′ and (6.6). It uses ordinary level traces as in §3, pp. 38–39, and the height splitting and comparison of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.4.6–8, pp. 1197–1200. The restrictions to pairs of kernels and normalized profiles give an internal criterion.

For each place $v$ of the inducing level, `FibreInversion` takes a `PlaceInverse` with a chosen trace, local transferred rows $R_{v,j_v}$ and inverse coefficients $c_v(j_v)$. For each tuple $j$ of choices it takes a `CompoundBranch` with orbital comparison and a corresponding `InducingFibre`. The branch places are identified with the places of the level by `loc`. Write $c(j)=\prod_v c_v(j_v)$, $\Delta_j$ for the finite transfer row of that branch, and $B_j$ for its sum of transferred stable forms on ambient tests. Define

$$
 E=\sum_j c(j)B_j,\qquad T_j(f)=\sum_\rho\Delta_j(\rho)\operatorname{tr}\rho(f).
$$

These are `endoscopic` and `row`, respectively.

`Matches` at $\pi$ concerns just the projected products of the form $k_i*k_k*k_i^*$ in `LevelKernel.pairs`. For each such generator $f$, there must be local tests $g_v$ giving the chosen ordinary trace product $\operatorname{tr}\pi(f)$. For every $j$ the same tests must supply a `Profile` for $r_v=R_{v,j_v}(g_v)$. This requires domination at the inducing tuple, a pure orbital constant term, and limiting values $a_v(h)r_v$ on its factors with $\int\prod_v a_v(h)\,d\mu(h)=1$ in branch coordinates. The weak convergence is part of `InducingFibre`.

First `row_product` gives $T_j(f)=\prod_v r_v$ by the inducing integral and its normalization. Expanding the product of the local inverse identities then proves $\sum_j c(j)T_j(f)=\operatorname{tr}\pi(f)$. The difference of these linear forms vanishes on the entire span by `on_pairs`.

Assuming `KernelAlgebra` and `KernelAlgebra.Translated` for the underlying kernels, `LevelKernel.interpolate_pairs` supplies an element of that span with any prescribed traces on the union of the supports of the $\Delta_j$ and $\{\pi\}$. Consequently `recover` gives

$$
 \sum_j c(j)\sum_\rho \Delta_j(\rho)a(\rho)=a(\pi)
$$

for arbitrary values $a$. Applying this to invariant weighted characters, `CompoundBranch.transferred_eq` gives `endoscopic_eq`, namely $E(f_G)=I_M(\pi,f_G)$ on every ambient test. Only the chosen ordinary trace uses a local factorization. The construction of the input comparison data, local inverses, profiles and kernel family is outside this criterion.

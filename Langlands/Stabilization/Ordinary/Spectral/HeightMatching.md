# Finite tensor expansions on a common height space

This lemma concerns the inducing term in the comparison leading to Arthur, *A stable trace formula I*, §6, pp. 88–89, Proposition 6.4 and (6.6). It is a derived use of the height splitting and comparison of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.4.6, pp. 1197–1198, and X.4.7–8, pp. 1198–1200.

Fix an `InducingFibre` $U$ for a compound branch $C$, and an inducing test $f$. The `density` is the evaluation of the orbital constant term at the bottom tuple against the tensor product of the limiting forms at height $h$.

`integrable` deduces integrability of this density from `Dominated`. The regular parameters accumulate at zero, so one can choose a sequence approaching zero inside the regular set along which the domination holds. Each term is a.e. strongly measurable by integrability for regular parameters and the nonzero bottom coefficient. `tensor_limit` gives a.e. convergence along this sequence. The limit is a.e. strongly measurable, and its norm is bounded by the same integrable majorant by taking limits on the intersection of the countably many conull sets.

`Expansion` adds a measure-preserving measurable equivalence $e$ from $(X,\nu)$ to the branch height space and a finite expansion of the orbital constant term as $\sum_j\bigotimes_v q_{j,v}$. At $e(x)$ assume the local limiting form on $q_{j,v}$ has value $a_{j,v}(x)r_{j,v}(x)$ almost everywhere, with $\prod_v a_{j,v}(x)=w_j(x)$ almost everywhere. Both the weights and the local values may vary with $x$.

`sum_integral` proves integrability of the **sum** on the right and the identity
$$
 \sum_{\rho\in\operatorname{supp}\Delta_C}
 \Delta_C(\rho)\operatorname{tr}\rho(f)
 =\int_X\sum_j w_j(x)\prod_v r_{j,v}(x)\,d\nu(x).
$$
Linearity and evaluation on pure tensors identify the pullback of the density almost everywhere, using finiteness of both index sets. The result follows by the change of variables and `InducingFibre.ordinary`. This proof requires no exchange of the integral with the separate tensor summands and imposes no mass-one condition on their weights. Existence of the expansion with the indicated local values remains a hypothesis.

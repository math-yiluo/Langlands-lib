# Recovering a compound row on the inducing height fibre

This is a derived calculation for the finite compound spectral expansion of Arthur, *A stable trace formula I*, §6, pp. 88–89, Proposition 6.4 and (6.6). It uses the splitting of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.4.6, pp. 1197–1198, and the comparison setting of X.4.7–8, pp. 1198–1200.

For a `CompoundBranch` $C$ above the inducing Levi $M$, `InducingFibre` specifies local limiting forms and a tuple $m$ of local Levis. The tuple must lift to the global bottom, have zero relative split subspace, and be the unique tuple with that subspace. The weak convergence of the endoscopic evaluations on its local orbital classes is required as in `HeightLimits`. Height integration always uses the measure in $C.Q$.

The span identity of `PlaceSpaces` gives $G(M)=U$, the complement of the diagonal. The coefficient $d(M,m)$ is nonzero by the criterion for the measure factor of $U$ and the zero subspace. The product rule `PlaceSpaces.product` at $m,m$ makes it idempotent, so `coefficient` gives $d(M,m)=1$. Conversely, any contributing tuple $j$ must lift to $M$ and satisfy $V(j)\le U$. Its measure factor requires $V(j)$ disjoint from $U$, whence $V(j)=0$ and `support` gives $j=m$.

Write $A(f)$ for `integral`, the integral over the height space of the limiting local forms evaluated on the orbital constant term for $m$ of the test corresponding to $f$. Assuming `Dominated` at $m$ for $f$, the preceding calculation collapses `HeightLimit.row_integral` to

$$
  \sum_{\rho\in\operatorname{supp}\Delta}\Delta(\rho)\,\operatorname{tr}\rho(f)=A(f).
$$

Here $\Delta=C.T.\mathrm{delta}$. The proof of `ordinary` identifies the inducing and invariant limits by uniqueness. `integral_pure` computes $A$ on a pure orbital tensor. If its local values are $a_v(h)r_v$ almost everywhere with $\int\prod_v a_v(h)\,d\mu(h)=1$, `normalized` yields $A(f)=\prod_v r_v$ by the product rule and integration against a constant.

With domination on all inducing tests and the kernel algebra for `interpolateLevi`, `isolate` constructs a test $f_\pi$ for each $\pi$, with trace $\mathbf{1}_{\rho=\pi}$ throughout the finite support. It gives $\Delta(\pi)=A(f_\pi)$, including zero off the support. `expansion` uses these integrals as coefficients of the invariant weighted characters on the ambient group by `CompoundBranch.transferred_eq`. This does not establish the required analytic estimates, local transfer identities or split-component hypotheses in general.

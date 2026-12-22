# Central translation on the local test quotients

The definitions implement pullback by a central point in the nonarchimedean rational charts of `SimultaneousTransfer`. They use the test spaces and orbital normalizations of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, pp. 34–35. The translation identities below are derived from those definitions.

Write $z$ for an $F$-point of the scheme-theoretic centre of $G$ and $w$ for such a point of the auxiliary group $G'_1$. The convention on tests is $P_z f(x)=f(zx)$. `source` uses pullback of a Schwartz–Bruhat function by a homeomorphism. `stable` preserves the inverse auxiliary character since $w$ commutes with the kernel. A compact bound on the projected support is multiplied by the inverse of the projection of $w$.

`regular` transports a regular point and its centralizer model using equality of the two twisted adjoints. `index` proves equality of the component indices by identifying the neutral subgroups through representability and the full subgroups through twisted conjugation. `Measures` asks that the two chosen neutral Haar measures agree under the identity on that subgroup. For these measures `source_orbital` proves

$$I(z\gamma,\omega,f)=I(\gamma,\omega,P_z f).$$

The quotient measures correspond by uniqueness in the integration formula. The integrands agree at every coset representative, with the same $\omega$ weight. When the weight is nontrivial on the neutral subgroup both integrands are zero. The equality of adjoints also identifies the discriminants.

For an auxiliary test the analogous argument uses the central measure compatibility in `StableSpace`, the surjectivity of the projection on points and the equality of the projected twisted adjoints. In characteristic zero `stable_orbital` sums this identity on the translated transversal and uses stable covariance at the identity to pass to the chosen transversal. This gives

$$S(w\delta_1,f_1)=S(\delta_1,P_w f_1).$$

The two identities imply preservation of the orbital kernels. `invariantMap` and `stableMap` are the induced maps on the actual quotients, with `invariant_eval` and `stable_eval` giving their coordinates. The points $z$ and $w$ are independent here. Relating the two translations by transfer also requires compatibility of the matching loci and factors.

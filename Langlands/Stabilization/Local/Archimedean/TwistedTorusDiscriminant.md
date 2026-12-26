# The discriminant $D_\star$ of a twisted torus as a product over orbits of roots

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, IX.1.4, printed
pp. 986–987 (PDF pp. 426–427): $D^{\widetilde G}_\star(\gamma)=
\prod_{\alpha\in\Sigma(T)_\theta}(1-(\alpha)(\gamma))$, the product over the
$\theta$-orbits of roots, which is $\det(1-\mathrm{ad}(\gamma))$ on
$\mathfrak g/\mathfrak t$.

## Setting

$D_\star$ is the Library's `starDiscriminant H σ`
(`Langlands/Stabilization/Local/Archimedean/HarishChandraMap.lean`): the determinant of
$1-\sigma$ on the sum $\mathfrak q$ of the root spaces (`rootSubmodule H`) when $\sigma$
preserves $\mathfrak q$, and $0$ otherwise. `IsRegularTwist H σ` says that $\sigma$
normalizes $\mathfrak h$ and fixes no vector outside $\mathfrak h$. The twists of the
twisted torus are $\sigma_X=\tau(X)\circ\sigma_0$ (`torusTwist`), with the hypotheses of
`TwistedTorusRoots.lean`.

## Contents

Namespace `Langlands.Stabilization.Local.Archimedean.TwistedTorus`.

- Linear algebra (any field $K$, finite-dimensional $V$): `blockDet f W` is $\det f|_W$ for
  an $f$-stable subspace $W$ ($0$ otherwise); `blockDet_of_mapsTo`, `blockDet_bot`
  ($=1$), `blockDet_sup` (multiplicative on a sum of two disjoint stable subspaces),
  `mapsTo_sup`, `mapsTo_id_sub`, `restrict_pow_apply`.
- `blockDet_cyclic`: if $x,sx,\dots,s^{n-1}x$ are independent ($n>0$) and $s^nx=cx$, then
  $\det(1-s)=1-c$ on their span.
- `rootBlock H T`, the sum of the weight spaces of a finite set $T$ of weights;
  `mapsTo_rootBlock`: it is stable under a twist when $T$ is. `rootOrbit σ hσ χ` is the
  orbit $\{\chi,\sigma\chi,\dots,\sigma^{n_\chi-1}\chi\}$ (`mem_rootOrbit_iff`,
  `mem_rootOrbit_self`, `twistWeight_mem_rootOrbit`, `twistWeight_mem_sdiff_rootOrbit`).
- `rootBlock_rootOrbit`, `linearIndependent_rootOrbit`: for $x\ne0$ in the root space of
  $\chi$, the vectors $\sigma^kx$, $0\le k<n_\chi$, form a basis of the sum of the root
  spaces of the orbit. `blockDet_rootOrbit`: $\det(1-\sigma)=1-(\chi)(\sigma)$ on it.
- `rootSubmodule_eq_rootBlock`: $\mathfrak q$ is the sum of the root spaces of the finite
  set of roots; `isCompl_rootSubmodule`: $\mathfrak g=\mathfrak h\oplus\mathfrak q$;
  `starDiscriminant_eq_blockDet`: $D_\star(\sigma)$ is `blockDet (id - σ) 𝔮`.
- For the twisted torus: `rootOrbit_torus` (the orbits do not depend on $X$),
  `exists_blockDet_torus_eq_prod` (for a twist-stable finite set $T$ of roots,
  $\det(1-\sigma_X)$ on `rootBlock H T` is $\prod_{\rho\in R}(1-(\rho)(\sigma_X))$ for a
  subset $R\subseteq T$ independent of $X$), `mapsTo_rootSubmodule_torus`, and the two
  results used for the Lemma of IX.1.4:
  - `exists_starDiscriminant_torus_eq_prod`: there is a finite set $R$ of roots with
    $D_\star(\sigma_X)=\prod_{\rho\in R}(1-(\rho)(\sigma_X))$ for every $X\in\mathfrak h$;
  - `isRegularTwist_torus_iff`: $\sigma_X$ is regular if and only if
    $D_\star(\sigma_X)\ne0$.

## Proofs

- `blockDet_sup`: the restriction to $W_1\oplus W_2$ is conjugate to the product map on
  $W_1\times W_2$ (`LinearMap.det_conj`, `LinearMap.det_prodMap`).
- `blockDet_cyclic`: on the span $W$, with basis $b_k=s^kx$, the restriction $f$ satisfies
  $f^n=c$. The characteristic polynomial of $f$ is monic of degree $n$, so
  $p=\chi_f-(X^n-c)$ has degree $<n$; by Cayley–Hamilton $p(f)=0$, and applying $p(f)$ to
  $b_0$ gives $\sum_{i<n}p_i\,b_i=0$, so $p=0$ by independence. Hence
  $\chi_f=X^n-c$ and $\det(1-f)=\chi_f(1)=1-c$ (`LinearMap.eval_charpoly`).
- `blockDet_rootOrbit`: the root space of $\sigma^k\chi$ is the line through $\sigma^kx$; the
  roots of the orbit are distinct, so these vectors are independent
  (independence of weight spaces), and `twistRootValue_spec` gives
  $\sigma^{n_\chi}x=(\chi)(\sigma)x$; apply `blockDet_cyclic`.
- `isCompl_rootSubmodule`: the weight spaces span $\mathfrak g$ and are independent; the zero
  weight space is $\mathfrak h$ and the others are the root spaces.
- `exists_blockDet_torus_eq_prod`: strong induction on $|T|$. For $\chi\in T$, $T$ is the
  disjoint union of the orbit of $\chi$ and the twist-stable set $T\setminus$orbit; the
  corresponding root blocks are independent, so `blockDet_sup` splits the determinant into
  $1-(\chi)(\sigma_X)$ and the determinant on the smaller block; the orbit of $\chi$ is the
  same for $\sigma_X$ and $\sigma_0$ (`rootOrbit_torus`), so the representatives do not
  depend on $X$.
- `isRegularTwist_torus_iff`: $\sigma_X$ preserves $\mathfrak h$ and $\mathfrak q$, so
  $D_\star(\sigma_X)=0$ exactly when $1-\sigma_X$ has a nonzero kernel vector in
  $\mathfrak q$ (`LinearMap.det_eq_zero_iff_ker_ne_bot`); by
  $\mathfrak g=\mathfrak h\oplus\mathfrak q$ this means a fixed vector outside
  $\mathfrak h$.

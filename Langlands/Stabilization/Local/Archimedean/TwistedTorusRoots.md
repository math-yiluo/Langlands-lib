# Roots of a split Cartan subalgebra under the twists of a twisted torus

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, IX.1.4, printed
pp. 986–988 (PDF pp. 426–428): the values $(\alpha)(\gamma)$ of the roots at a point
$\gamma$ of the twisted torus, and formula (1) of the proof of the Lemma,
$\partial_H(\alpha)(\gamma)=-\langle N_\alpha,H\rangle(\alpha)(\gamma)$, which says that
$(\alpha)(\exp(X)\gamma_0)=(\alpha)(\gamma_0)\exp(\pm N_\alpha(X))$ with $N_\alpha$ the sum
of the roots of the $\theta$-orbit of $\alpha$.

## Setting

$\mathfrak h$ is a split Cartan subalgebra (`Langlands.Algebra.HarishChandra.IsSplitCartan`)
of a finite-dimensional complex Lie algebra $\mathfrak g$: its weight spaces span
$\mathfrak g$, the zero weight space is $\mathfrak h$, the root spaces are lines and every
root $\chi$ has an $\mathfrak{sl}_2$-triple $(e,f,h)$ with $e$ of weight $\chi$, $f$ of
weight $-\chi$, $[e,f]=h$, $\chi(h)=2$. An automorphism $\sigma$ with
$\sigma(\mathfrak h)\subseteq\mathfrak h$ is a twist. The orbit length
$n_\chi$ (`twistOrbitLength`) and the scalar $(\chi)(\sigma)$ (`twistRootValue`, by which
$\sigma^{n_\chi}$ acts on the root space of $\chi$) are the definitions of
`Langlands/Stabilization/Local/Archimedean/ArthurCasimir.lean`.

## Contents

Namespace `Langlands.Stabilization.Local.Archimedean.TwistedTorus`.

- `iSupIndep_weightSpace`, `weight_eq_of_mem`, `exists_smul_eq_of_mem`: the weight spaces are
  independent, a nonzero vector has at most one weight, and a root space is the line through
  any of its nonzero vectors.
- `cartanTwist σ hσ : H ≃ₗ[ℂ] H` is the restriction of $\sigma$ to $\mathfrak h$ and
  `twistWeight σ hσ χ = χ ∘ (cartanTwist σ hσ)⁻¹` is the action $\chi\mapsto\sigma\chi$ on
  weights. `map_mem_weightSpace` and `pow_mem_weightSpace`: $\sigma^k$ maps the weight space
  of $\chi$ into that of $\sigma^k\chi$; `twistWeight_mem_cartanRoots`: twists permute the
  roots.
- `cartanRoots_finite`: the set of roots is finite. `twistOrbitLength_spec`: $n_\chi>0$,
  $\sigma^{n_\chi}\chi=\chi$, and $n_\chi$ is the least such exponent
  (`twistOrbitLength_eq_of_spec` characterizes it; `iterate_twistWeight_ne`: the roots
  $\sigma^k\chi$, $0\le k<n_\chi$, are distinct).
- `twistRootValue_spec`: $\sigma^{n_\chi}x=(\chi)(\sigma)\,x$ on the root space of $\chi$;
  `twistRootValue_ne_zero`: $(\chi)(\sigma)\ne0$; `twistOrbitLength_neg`:
  $n_{-\chi}=n_\chi$; `twistRootValue_neg_mul`: $(-\chi)(\sigma)\,(\chi)(\sigma)=1$.
- For a twisted torus: `τ X` is the adjoint action of $\exp X$, described by
  `IsWeightExponential` ($\tau(X)=\exp\chi(X)$ on the weight space of $\chi$), and
  $\sigma_X=\tau(X)\circ\sigma_0$ (`torusTwist`). `torus_apply_cartan`, `twist_mem`,
  `cartanTwist_torus`, `twistWeight_torus`: $\tau(X)$ fixes $\mathfrak h$, so $\sigma_X$ is a
  twist acting on weights as $\sigma_0$ does; `twistOrbitLength_torus`: the orbit lengths do
  not depend on $X$.
- `orbitSum σ₀ hσ₀ χ X` $=N_\chi(X)=\sum_{1\le i\le n_\chi}(\sigma_0^i\chi)(X)$, linear in $X$
  (`orbitForm`, `coe_orbitForm`). `twistRootValue_torus`:
  $(\chi)(\sigma_X)=(\chi)(\sigma_0)\exp N_\chi(X)$; `twistRootValue_torus_neg_mul`:
  $(-\chi)(\sigma_X)\,(\chi)(\sigma_X)=1$.

## Proofs

- Independence of the weight spaces follows from Mathlib's independence of the generalized
  weight spaces of the abelian $\mathfrak h$ (`LieModule.iSupIndep_genWeightSpace`), each
  weight space lying in the generalized one; the root spaces have dimension one
  (`IsSplitCartan.finrank_weightSpace`), which gives `exists_smul_eq_of_mem`.
- $\sigma[h,x]=[\sigma h,\sigma x]$ gives `map_mem_weightSpace`. Every weight with a nonzero
  weight space is the weight of a vector of a weight basis
  (`IsSplitCartan.nonempty_weightBasis`, `WeightBasis.exists_index`, in
  `Langlands/Algebra/HarishChandra/BorelIndependence.lean`), so these weights form a finite
  set; with injectivity of `twistWeight` the orbit of a root is periodic, so the least
  period $n_\chi$ exists.
- On the line of $\chi$, $\sigma^{n_\chi}$ is a scalar; it is nonzero since $\sigma$ is
  injective.
- `twistRootValue_neg_mul`: with the $\mathfrak{sl}_2$-triple $(e,f,h)$ of $\chi$,
  $\sigma^{n_\chi}h=[\sigma^{n_\chi}e,\sigma^{n_\chi}f]=(\chi)(\sigma)(-\chi)(\sigma)h$;
  since $\sigma^{n_\chi}$ fixes $\chi$, applying $\chi$ to both sides
  ($\chi(h)=2\ne0$) gives $(\chi)(\sigma)(-\chi)(\sigma)=1$.
- `twistRootValue_torus`: by induction, $\sigma_X^k x=\exp\big(\sum_{1\le i\le k}
  (\sigma_0^i\chi)(X)\big)\,\sigma_0^k x$ for $x$ of weight $\chi$ (`torusTwist_pow_apply`),
  since $\sigma_0^kx$ has weight $\sigma_0^k\chi$ and $\tau(X)$ multiplies it by
  $\exp(\sigma_0^k\chi)(X)$; take $k=n_\chi$.

# The normalized long intertwining operator at an exceptional point

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.1,
p. 114) study an exceptional quasicharacter \(\omega\) and its normalized long
intertwining operator. This module proves that the limit
\[
  \lim_{\nu \to 0}
    \Bigl(\prod_{\alpha > 0} \Lambda_\alpha(z_\alpha(\nu))\Bigr)^{-1}
    M(w_0, \nu) f
\]
exists. Here \(\Lambda_\alpha\) is the completed L-function of the root character
\(\chi_\alpha = \omega_\alpha^n\) in Tate's normalization
(`HeckeCharacter.IsCompletedLFunction`), \(z_\alpha(\nu) = n(\nu_i - \nu_j)\)
for \(\alpha = (i,j)\), \(i<j\), and \(w_0\) is the longest permutation. This
is the normalization of `IsKPExceptionalResidue`. The local factor of
Kazhdan and Patterson at a complex place (§I.6, p. 101) is \(\pi\) times Tate's
(Tate, *Number theoretic background*, Corvallis 1979, (3.2.1), p. 13), and
their other local factors are Tate's. So their operator
\(\tilde I_{w_0}(f, \omega)\) of p. 114 is \(\pi^{-r_2 r(r-1)/2}\) times the
limit above, where \(r_2\) is the number of complex places of \(K\) (see the
page of `KPExceptionalResidueStatement`). Both limits exist or fail to exist
together.

The module derives the existence of the limit from the holomorphy of the
L-normalized continued intertwining integrals near the closed positive chamber,
the proposition `KPNormalizedIntertwiningHolomorphyProperties`
(Kazhdan–Patterson, pp. 110–113).

The limit is taken as in `IsKPExceptionalResidue`: through the points \(\nu\)
of the domain of holomorphy \(U\) at which every \(\Lambda_\alpha\) is
holomorphic at \(z_\alpha(\nu)\).

## The analytic core

- `eventually_ne_zero_of_eq_inv`: let \(\Lambda : \mathbb C \to \mathbb C\) be
  meromorphic at \(a\) and not identically zero near \(a\). Suppose
  \(1/\Lambda\) agrees near \(a\), wherever \(\Lambda\) is holomorphic, with a
  function \(g\) continuous at \(a\). Then \(\Lambda\) does not vanish at the
  points near \(a\) at which it is holomorphic. Away from \(a\) this is the
  dichotomy for meromorphic functions
  (`MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero`). At \(a\) itself,
  \(\Lambda g = 1\) on a punctured neighbourhood, so
  \(\Lambda(a)g(a) = 1\) by continuity.

- `exists_tendsto_inv_prod_mul_of_eq_mul`: let \(\Lambda_{ij}\) (\(i<j\)) be
  meromorphic on \(\mathbb C\) and not identically zero near any point. Suppose
  their reciprocals agree near \(0\) and near \(1\), wherever \(\Lambda_{ij}\)
  is holomorphic, with analytic functions \(g_{ij}\) and \(c_{ij}\). Let \(I\)
  be continuous on the open set \(U\), and \(h\) continuous on a neighbourhood
  \(W\) of \(0\), with
  \[
    \Bigl(\prod_{i<j} \Lambda_{ij}(1+z_{ij}(\nu))\Bigr) I(\nu)
      = \Bigl(\prod_{i<j} \Lambda_{ij}(z_{ij}(\nu))\Bigr) h(\nu)
  \]
  at every \(\nu \in W \cap U\) at which all these values of the
  \(\Lambda_{ij}\) are holomorphic. Then
  \(F(\nu) = (\prod_{i<j}\Lambda_{ij}(z_{ij}(\nu)))^{-1} I(\nu)\) has a
  limit as \(\nu \to 0\) through the domain
  \(\mathrm{Dom} = \{\nu \in U : \Lambda_{ij}
  \text{ holomorphic at } z_{ij}(\nu) \ \forall i<j\}\).

  Proof. Put \(N(\nu) = (\prod_{i<j} c_{ij}(1+z_{ij}(\nu)))\, h(\nu)\). On a
  neighbourhood \(V\) of \(0\):
  - \(N\) is continuous;
  - each \(\Lambda_{ij}\) is nonzero wherever it is holomorphic, both at
    \(z_{ij}(\nu)\) and at \(1+z_{ij}(\nu)\) (by
    `eventually_ne_zero_of_eq_inv`);
  - \(c_{ij}(1+z_{ij}(\nu)) = \Lambda_{ij}(1+z_{ij}(\nu))^{-1}\) wherever the
    right side is holomorphic.

  So \(F\) is continuous at every point of \(\mathrm{Dom} \cap V\). On the
  subset \(G\) where every \(\Lambda_{ij}\) is also holomorphic at
  \(1+z_{ij}(\nu)\), the identity gives \(F = N\). That subset is dense
  (`dense_setOf_forall_analyticAt_affine`), so \(F = N\) on all of
  \(\mathrm{Dom}\cap V\) (`Set.EqOn.of_subset_closure`). Hence \(F\) tends to
  \(N(0)\).

## The cover

The section `Cover` uses the variables of
`KPNormalizedIntertwiningHolomorphyProperties`: the cocycle data `D` of a cover
of \(GL_r(\mathbb A_K)\), the parameter `c`, the lift `σ` of the rational
points, the character `ε` of the coefficients, and a measure `μ` on
\(\mathbb A_K\).

`KPExceptionalLongIntertwiningLimit D c hOpen hπ hA σ hσ ε μ` is the
proposition with these premises:
- `KPNormalizedIntertwiningHolomorphyProperties` for the cover;
- `μ` is an additive Haar measure with \(\operatorname{meas}(\mathbb A_K/K)=1\)
  (`IsCovolumeOneAdeleHaar`);
- `ω` is an exceptional quasicharacter extending `ε`
  (`IsKPEisensteinCharacter`, `IsKPAdelicExceptionalCharacter`) with real
  exponent `l`, root characters `χ i j` and completed L-functions `Λ i j`;
- `Iw ν f` continues the long intertwining integral. Where
  \(\lambda + \operatorname{Re}\nu - \rho\) lies in the open dominant chamber,
  `borelIntertwiningIntegral … Fin.revPerm (F ν) g =
  borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g`, and
  `ν ↦ Iw ν f g` is meromorphic with domain of holomorphy `U`.

These are the hypotheses on `Iw` in `KPExceptionalGlobalKernelProperties`. The
conclusion is the first assertion of that proposition: some `Ĩ` satisfies
`IsKPExceptionalResidue D (kpEisensteinSections …) Λ Iw U Ĩ`.

`kpExceptionalLongIntertwiningLimit` proves it. `Ĩ f g` is defined as the
limit (`limUnder`) of the normalized `Iw ν f g` along the residue filter, so it
remains to show that this limit exists for every `f` and `g`:
- Apply `KPNormalizedIntertwiningHolomorphyProperties` with
  \(w = w_0\) (`Fin.revPerm`), \(M = \) `Iw · f`, \(D_M = U\), at
  \(\nu_0 = 0\). The point \(\lambda\) lies in the closed dominant chamber,
  since \(n(\lambda_i - \lambda_j) = j - i\)
  (`IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`). The height character
  of the premise matches because \(w_0^{-1} = w_0\). The set of inversions of
  \(w_0\) is the set of all positive roots.
- This yields a neighbourhood \(W\) of \(0\) and, for each `g`, a function
  \(h\) holomorphic on \(W\) satisfying the identity of the analytic core.
- The remaining hypotheses of `exists_tendsto_inv_prod_mul_of_eq_mul` come from
  the Library:
  - meromorphy of `Λ i j` (from `IsCompletedLFunction`);
  - `HeckeCharacter.IsCompletedLFunction.not_eventually_eq_zero`;
  - the reciprocal near \(0\):
    `IsKPAdelicExceptionalCharacter.exists_analyticAt_inv_completedLFunction`;
  - the reciprocal near \(1\):
    `HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq`. Here
    \(|\chi_{ij}| = \|\cdot\|^{j-i}\)
    (`IsKPAdelicExceptionalCharacter.norm_rootCharacter`), so \(s = 1\) lies in
    the half-plane \(1 < (j - i) + \operatorname{Re} s\);
  - continuity of `Iw · f g` on `U` (from `IsMeromorphicOn`).

The module states and proves this reduction. It does not prove
`KPNormalizedIntertwiningHolomorphyProperties`, which is a premise.

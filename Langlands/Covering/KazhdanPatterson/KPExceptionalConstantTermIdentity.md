# The Borel constant term of the exceptional residue

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.1,
p. 114) observe that at an exceptional quasicharacter \(\omega\) the constant
term along the Borel subgroup of the residue \(\theta(\cdot, f)\) of the
Eisenstein series is the normalized long intertwining operator
\(\tilde I_{w_0}(f, \omega)\). This module proves that identity on the cover
given by a restricted-product cocycle, as the proposition
`KPExceptionalConstantTermIdentity`, proved by
`kpExceptionalConstantTermIdentity`.

Both sides are limits as \(\nu \to 0\) taken as in `IsKPExceptionalResidue`:
\[
  \theta f = \lim_{\nu \to 0}
    \Bigl(\prod_{\alpha > 0} \Lambda_\alpha(z_\alpha(\nu))\Bigr)^{-1} E(\nu, f),
  \qquad
  \tilde I f = \lim_{\nu \to 0}
    \Bigl(\prod_{\alpha > 0} \Lambda_\alpha(z_\alpha(\nu))\Bigr)^{-1} I_w(\nu, f),
\]
where \(\Lambda_\alpha\) is the completed L-function of the root character
\(\chi_\alpha\) in Tate's normalization (`HeckeCharacter.IsCompletedLFunction`),
\(z_\alpha(\nu) = n(\nu_i - \nu_j)\) for \(\alpha = (i, j)\), \(i < j\), and
\(I_w(\nu, f)\) is the function with
\(M(w_0, \nu) f (g) = \delta^{w_0 \nu}(t)\, I_w(\nu, f)(g)\) for an Iwasawa
diagonal \(t\) of \(g\). In the normalization of Kazhdan and Patterson both
limits are multiplied by the same constant \(\pi^{-r_2 r(r-1)/2}\), \(r_2\) the
number of complex places of \(K\) (see the page of
`KPExceptionalResidueStatement`), so the identity is the same in either
normalization.

## The statement

`KPExceptionalConstantTermIdentity D c hOpen hπ hA σ hσ ε μ` assumes

- `KPEisensteinUniformHolomorphyProperties`: the continued Eisenstein series
  are continuous and left invariant under the rational points on their domain
  \(U\), and the series normalized by \(\prod_{\alpha>0}\Lambda_\alpha\) is
  holomorphic in \(\nu\) near \(0\), locally uniformly in \(g\);
- `KPContinuedConstantTermProperties`: for a covolume-one Haar measure
  \(\mu'\) on \(\mathbb A_K\), the Borel constant term of the continued series
  is \(\sum_w \delta^{w\nu}(t)\, M_w(\nu)\) on \(U \cap D_M\), with continued
  intertwining integrals \(M_w\) meromorphic on an open dense \(D_M\);
- `KPNormalizedIntertwiningHolomorphyProperties`: for a continuation \(M_w\)
  meromorphic with domain of holomorphy \(D_M\), and \(\nu_0\) in the closed
  positive chamber, there are a neighbourhood \(W\) of \(\nu_0\) and, for each
  \(g\), a function \(h\) holomorphic on \(W\) such that
  \(\prod_{\alpha \in N(w)} \Lambda_\alpha(1 + z_\alpha)\, M_w(\nu)(g) =
  \prod_{\alpha \in N(w)} \Lambda_\alpha(z_\alpha)\, h(\nu)\) at every
  \(\nu \in W \cap D_M\) at which all the factors \(\Lambda_\alpha\) at
  \(z_\alpha\) and at \(1 + z_\alpha\), \(\alpha \in N(w)\), are analytic.
  Here \(z_{ij} = n(\nu_i - \nu_j)\) and \(N(w)\) is the set of inversions of
  \(w\) (`permutationInversions`);
- that \(\mu\) is an additive Haar measure on \(\mathbb A_K\) with
  \(\mathrm{vol}(\mathbb A_K / K) = 1\) (`IsCovolumeOneAdeleHaar`).

It then takes the data of `KPExceptionalGlobalKernelProperties`: an
exceptional \(\omega\) with exponent \(l\), its root characters \(\chi\) and
completed L-functions \(\Lambda\), families `Eis` and `Iw` with domain `U`
that agree with the Eisenstein series and the long intertwining integral on
the dominant chamber and are meromorphic on `U`, and residues `θ` of `Eis`
and `Ĩ` of `Iw`. Its conclusion is
`borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f) = Ĩ f`
for every `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω`.

## Auxiliary results

- `isCovolumeOneAdeleHaar_unique`: two additive Haar measures on
  \(\mathbb A_K\) giving \(\mathbb A_K / K\) volume one are equal. Haar
  measures differ by a scalar (`Measure.isAddLeftInvariant_eq_smul`), and both
  give the fundamental domain `adeleCovolumeDomain K` measure one
  (`measure_adeleCovolumeDomain`).
- `tendstoLocallyUniformly_of_locallyUniformHolomorphic`: if \(H(\nu, g)\) is
  holomorphic in \(\nu\) on a neighbourhood \(W\) of \(\nu_0\) and bounded on
  \(W \times C\) for each compact \(C\), and \(\Phi(\nu) = H(\nu)\) eventually
  along a filter \(L \le \mathcal N(\nu_0)\), then \(\Phi(\nu) \to H(\nu_0)\)
  locally uniformly along \(L\). The Cauchy estimate
  `norm_fderiv_le_of_forall_norm_le` bounds the derivative in \(\nu\) on a
  ball, uniformly for \(g\) in a compact neighbourhood, and the mean value
  inequality gives a Lipschitz bound in \(\nu\).
- `tendsto_inv_prod_mul_of_eventually_eq_mul`: if eventually
  \((\prod_{q\in N}\Lambda_1(q,\nu))\, I(\nu) = (\prod_{q\in N}\Lambda(q,\nu))\,
  h(\nu)\) with all factors nonzero, \(c(q,\nu) = \Lambda_1(q,\nu)^{-1} \to
  a_q\) and \(h \to b\), then \((\prod_{q\in N}\Lambda(q,\nu))^{-1} I(\nu) \to
  (\prod_q a_q)\, b\).
- `eventually_forall_lt_affine`: a property holding near \(b\) for each pair
  \(i < j\) holds at \(b + n(\nu_i - \nu_j)\) for all pairs at once, for
  \(\nu\) near \(0\).

## The proof

`kpExceptionalConstantTermIdentity` fixes \(f\) and \(g\) and applies
`kpExceptionalBorelConstantTermLimit` (module
`KPExceptionalBorelConstantTermLimit`) along the filter
\(\mathcal N_T(0)\), where \(T\) is the set of \(\nu \in U \cap D_M\) at which
every \(\Lambda_{ij}\) is analytic at \(n(\nu_i - \nu_j)\) and at
\(1 + n(\nu_i - \nu_j)\). This filter is nontrivial
(`neBot_nhdsWithin_kpExceptionalResidueDomain`, with
`dense_setOf_forall_analyticAt_affine` for the density of the points where
the factors at \(1 + n(\nu_i - \nu_j)\) are analytic), and it is finer than
the filter of `IsKPExceptionalResidue`, so `θ f` and `Ĩ f` are also the limits
along it. The steps are these.

1. **Reciprocals.** There is a function \(g_{ij}\) analytic at \(0\) with
   \(g_{ij}(s) = \Lambda_{ij}(s)^{-1}\) at every \(s\) near \(0\) at which
   \(\Lambda_{ij}\) is analytic
   (`IsKPAdelicExceptionalCharacter.exists_analyticAt_inv_completedLFunction`),
   and a function \(c_{ij}\) analytic at \(1\) with \(c_{ij}(s) =
   \Lambda_{ij}(s)^{-1}\) at every \(s\) near \(1\) at which \(\Lambda_{ij}\)
   is analytic (`HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq`:
   by `IsKPAdelicExceptionalCharacter.norm_rootCharacter` the root character
   has absolute value \(\|\cdot\|^{j-i}\), and \(1 < (j - i) + 1\)). The
   restriction to regular arguments matters because \(\Lambda_{ij}\) may take
   an arbitrary value at a pole. So on
   \(T\), near \(0\), the factors at \(n(\nu_i - \nu_j)\) and at
   \(1 + n(\nu_i - \nu_j)\) are nonzero (`eventually_ne_zero_of_eq_inv`).
2. **The residue θ.** By the uniform holomorphy clause the normalized series
   equals a family \(H(\nu)\) holomorphic near \(0\) and locally bounded, so it
   converges locally uniformly to \(H(0)\) along \(\mathcal N_T(0)\)
   (`tendstoLocallyUniformly_of_locallyUniformHolomorphic`). Hence
   \(\theta f = H(0)\), and \(H(0)\) is continuous and left invariant under
   the rational unipotent radical, as a locally uniform limit of such
   functions.
3. **Simple roots.** For a simple root \((k, k+1)\) the root character is
   \(\|\cdot\|\) (`IsKPAdelicExceptionalCharacter.rootCharacter_eq`), so
   \(\Lambda_{k,k+1}\) has a pole at \(0\) and \(g_{k,k+1}(0) = 0\)
   (`HeckeCharacter.IsCompletedLFunction.eq_zero_of_eq_inv_of_eq_norm`).
4. **Weyl terms.** The point \(0\) lies in the closed positive chamber
   because \(n(l_i - l_j) = j - i\)
   (`IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`). The constant term
   formula holds for the measure \(\mu' = \mu\)
   (`isCovolumeOneAdeleHaar_unique`). For each \(w\), the holomorphy of the
   normalized intertwining integral at \(w^{-1}\) and
   `tendsto_inv_prod_mul_of_eventually_eq_mul` show that
   \((\prod_{\alpha\in N(w^{-1})}\Lambda_\alpha(z_\alpha))^{-1}\,
   \delta^{w^{-1}\nu}(t)\, M_{w^{-1}}(\nu)(g)\) has a limit. The Weyl sum is
   reindexed by \(w \mapsto w^{-1}\) (`Equiv.sum_comp`) to match the
   indexing of `kpExceptionalBorelConstantTermLimit`.
5. **The long term.** On \(D_M \cap U\), \(M_{w_0}(\nu)(g) = I_w(\nu, f)(g)\).
   The function \(\nu \mapsto M_{w_0}(\nu)(g)\) is meromorphic with domain of
   holomorphy \(D_M\) (from `KPContinuedConstantTermProperties`), and
   \(\nu \mapsto I_w(\nu, f)(g)\) is meromorphic with domain of holomorphy
   \(U\). In the dominant chamber the Borel intertwining integral of the flat
   section equals both \(\delta^{w_0\nu}(t)\, M_{w_0}(\nu)(g)\) and
   \(\delta^{w_0\nu}(t)\, I_w(\nu, f)(g)\); cancelling the nonzero height
   character gives agreement on the dominant chamber, which is open and
   nonempty, and in particular on its intersection with both domains.
   `IsMeromorphicOn.eqOn_of_eqOn_open` extends this agreement to all of
   \(D_M \cap U\).
6. **Conclusion.** `kpExceptionalBorelConstantTermLimit` gives that the Borel
   constant term of \(H(0)\) at \(g\) is \(\tilde I f(g)\), and \(H(0) =
   \theta f\).

The proposition takes the analytic properties of the continued Eisenstein
series and intertwining integrals as hypotheses. This file does not prove
`KPEisensteinUniformHolomorphyProperties`,
`KPContinuedConstantTermProperties` or
`KPNormalizedIntertwiningHolomorphyProperties`.

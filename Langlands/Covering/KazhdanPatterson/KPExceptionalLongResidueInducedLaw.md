# The left transformation law of the exceptional long residue

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984,
§II.1, pp. 113–114) regard the normalized long intertwining operator
\(\tilde I_{w_0}(\cdot,\omega)\) as a map from \(\mathcal F_0(\omega)\) to the
space induced from the conjugate character \({}^{w_0}\omega\). The module
`KPExceptionalLongResidueInducedLaw` proves the left transformation law behind
this, for the data of `KPExceptionalLongResidueLocalFactorizationProperties`.
These data give a family \(\nu\mapsto I_\nu f(g)\) (`Iw`), meromorphic in
\(\nu\) on a set \(V\), which in the convergence chamber is the long
intertwining integral of the flat family through \(f\) divided by the height
character; and
a limit \(\tilde I f\) of
\((\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j)))^{-1}I_\nu f\) as \(\nu\to0\) in
\(V\) (`IsKPExceptionalResidue`). Here \(\nu\) is *in the convergence
chamber* when \(l+\operatorname{Re}\nu-\rho\) lies in the open dominant Weyl
chamber, \(\rho\) the half-sum of the positive roots; equivalently every
adjacent difference of \(l+\operatorname{Re}\nu\) is strictly greater than
\(1\) (`IsKPEisensteinDominant`), the range of absolute convergence in
Kazhdan–Patterson §II.1, pp. 108–109.

## Results

- `kpLongResidue_apply_eq_const_mul`: let \(f\in\mathcal F_0(\omega)\),
  \(g_1,g_2\) in the cover and \(\kappa\in\mathbb C\). If
  \(I_\nu f(g_1)=\kappa\,I_\nu f(g_2)\) for every \(\nu\) in the
  convergence chamber, and the residue
  filter at \(0\) is nontrivial, then
  \(\tilde I f(g_1)=\kappa\,\tilde I f(g_2)\).
- `kpLongIntertwining_eq_kpNormalizedIntertwining`: in the convergence chamber,
  \(I_\nu f\) equals `kpNormalizedIntertwining` for \(w_0\) (`Fin.revPerm`)
  applied to the flat family `flatBorelFamily p f ν` at \(\nu\).
- `isBorelInducedLaw_kpLongResidue`: let \(\omega_1\) be the conjugate of
  \(\omega\) by \(\sigma(P_{w_0})\) (`IsConjugateCharacter`) and \(\mu\) an
  adelic Haar measure of covolume one. With a nontrivial residue filter,
  \(\tilde I f\) satisfies `IsBorelInducedLaw` for \(\omega_1\):
  \(\tilde I f(me)=\omega_1(m)\delta^{1/2}(m)\tilde I f(e)\) for \(m\) in
  the preimage of the power center, and \(\tilde I f(ue)=\tilde I f(e)\) for
  the unipotent lifts \(u\).

## Proofs

`kpLongResidue_apply_eq_const_mul`. Both \(\nu\mapsto I_\nu f(g_1)\) and
\(\nu\mapsto\kappa I_\nu f(g_2)\) are meromorphic on \(V\) (`hmero`, and
`IsMeromorphicOn.mul_const`). They agree on the convergence chamber, which is open and nonempty
(`isOpen_setOf_isKPEisensteinDominant`,
`nonempty_setOf_isKPEisensteinDominant`), so by the identity theorem
`IsMeromorphicOn.eq_of_eqOn_isOpen` they agree at every point of \(V\). Hence
the normalized functions whose limit is \(\tilde I f(g_1)\) agree, on the
residue filter, with \(\kappa\) times those whose limit is
\(\tilde I f(g_2)\). Uniqueness of limits along the nontrivial filter
(`tendsto_nhds_unique`) gives the claim.

`kpLongIntertwining_eq_kpNormalizedIntertwining`. Choose an Iwasawa diagonal
\(t\) of \(p(g)\) (`exists_isBorelIwasawaDiagonal`). The chamber hypothesis
writes the intertwining integral at \(g\) as
\(e^{\langle w_0\nu,H(t)\rangle}I_\nu f(g)\), and
`borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining` writes it as the
same height character times `kpNormalizedIntertwining`; the permuted parameter
\(\nu\circ w_0^{-1}\) is \(\nu\circ\mathrm{rev}\). The height character is an
exponential (`borelHeightCharacter_eq_exp_sum`), hence nonzero, and cancels.

`isBorelInducedLaw_kpLongResidue`. For each \(\nu\), the function
`kpNormalizedIntertwining` of the flat family through \(f\) satisfies the law
for \(\omega_1\) (`isBorelInducedLaw_kpNormalizedIntertwining`, using
`isFlatBorelFamily_flatBorelFamily`). In the chamber it equals \(I_\nu f\), so
each clause of the law is an identity \(I_\nu f(g_1)=\kappa I_\nu f(g_2)\) in
the chamber, with \(\kappa=\omega_1(m)\delta^{1/2}(m)\) for the torus clause
and \(\kappa=1\) for the unipotent clause.
`kpLongResidue_apply_eq_const_mul` carries both to \(\tilde I f\).

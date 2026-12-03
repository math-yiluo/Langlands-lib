# Coefficient tensors in the compact product chart

The comparisons in namespace `Langlands.Plancherel` use the setting of
`CompactProductChartCoefficient`. It consists of a locally compact, second countable, Hausdorff
nonarchimedean group \(G\) with Borel structure, a semidirect decomposition
`h : IsSemidirectDecomposition P M U` with closed \(P\), \(U\) and continuous Levi projection,
`K : OpenSubgroup G` with compact underlying set and \(G=PK\) (`hPK`), continuous positive
characters `ν i` of \(M\), unimodularity `hG` and the modulus comparison `hδ` on \(P\). They
also include a smooth complex representation `A` of \(M\), whose twist by an unramified
parameter \(z\) is written \(B(z)\). As there, \(\kappa_z\), \(\kappa^\vee_z\) and
\(\kappa_{2,z}\) are `unramifiedNormalizedInductionCompactEquiv`, `normalizedDualCompactEquiv`
and `productInducedCompactEquiv` at \(z\), and \(\operatorname{chart}_w\) is
`normalizedCompactProductChart` at \(w\).

- `coefficientMap_comp_compactProductChart` is `coefficientMap_compactProductChart` with
  `CompactInduction.coefficientMap` of \(B(z)\) and \(\kappa_{2,z}^{-1}\) composed into one
  linear map. That map is applied to \(\operatorname{chart}_w(a\otimes b)\) and evaluated at
  \(x\in G\). The result is
  \(\int_K\langle(\kappa^\vee_z)^{-1}(b)(k),\ \kappa_z^{-1}(a)(kx)\rangle\,d\kappa(k)\), with
  \(\kappa\) the Haar probability `CompactInduction.measure K hK`.
- `productInducedCompactEquiv_coefficientTensorEquiv_symm_tmul` concerns any two parameters
  \(z,w\), an admissibility witness `hA` of \(B(z)\), a vector \(v\) of the normalized induction
  of \(B(z)\) and a vector \(\ell\) of its smooth dual. It states
  \[
  \kappa_{2,z}\bigl(\Theta^{-1}(v\otimes\ell)\bigr)
    =\operatorname{chart}_w\bigl(\kappa_z(v)\otimes\kappa^\vee_z(E(\ell))\bigr),
  \]
  where \(\Theta\) is `CompactInduction.coefficientTensorEquiv` and \(E\) is
  `CompactInduction.integralDualEquiv`. \(E\) identifies the smooth dual of the induced
  representation with the induction of the smooth dual by the probability-normalized pairing
  over \(K\) (`integralDualEquiv_pairing`).
  The proof uses the definition of \(\Theta^{-1}\) on a pure tensor, which is
  `normalizedProductInductionTensorEquiv` of \(v\otimes E(\ell)\), and the definition of the
  chart at \(z\). It cancels \(\kappa_z^{-1}\kappa_z\) and \((\kappa^\vee_z)^{-1}\kappa^\vee_z\)
  and finishes with `normalizedCompactProductChart_eq`, which replaces the chart at \(z\) by the
  chart at \(w\).

- `compactCoefficientTensorEquiv_symm_tmul` expresses the same equality for the inverse of
  the composite that takes the inverse compact product picture and then the coefficient tensor.
  The proof reverses the order of the two equivalences with `LinearEquiv.symm_trans_apply`
  and cancels the double inverse with `LinearEquiv.symm_symm`.

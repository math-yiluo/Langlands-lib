# Laurent dependence of the rank-one genuine intertwining integral

Let \(F\) be a nonarchimedean local field, \(\widetilde G\) the extension of
\(\mathrm{GL}_{m+1}(F)\) by a central cocycle \(\sigma\) with values in
\(\mu_n(F)\), \((n:F)\ne0\), whose values on the diagonal torus are given by
`torusPairing H c`, with a local splitting \(D\). Let \(s=(k\,k')\) with
\(k'=k+1\) be a simple reflection, \(g\) a lift of its permutation matrix,
and \(\tilde x(\xi)\) the lift `kpTransvectionLift` of the elementary matrix
\(1+\xi E_{kk'}\). For a datum \(Q\) (`KPPrincipalSeriesCharacter`), a vector
\(v\) of its genuine principal series with scalar function \(S_v\), and
\(x\in\widetilde G\), the rank-one standard integral is
\[
\mathrm{simpleScalar}(Q,v,x)=\int_F S_v\bigl(g^{-1}\tilde x(\xi)\,x\bigr)\,d\xi
\]
(module `Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner`). This
module proves that for the unramified twists \(P_z\) of a datum \(P\) and the
unramified sections \(S_z f\) of a fixed vector \(f\), this integral times the
reciprocal Euler factor of the root power character is a finite Laurent
polynomial in \(z\) on the rank-one convergence region. This is the rank-one
case of Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Proposition I.2.3(b) and its proof on pp. 64–65 (PDF pp. 31–32),
in the form used for the regularization on p. 66 (PDF p. 33).

The Lean proof follows the source in splitting the root integral into a
compact part and a tail on which the integrand is computed by the rank-one
Bruhat decomposition. Where the source splits the tail into classes modulo
\(n\)-th powers and sums the resulting series, the proof here compares the
tail with a rescaled copy of itself.

## Locally constant integrands

- `isLocallyConstant_of_mul_mem`: a function on a topological group that is
  right invariant under an open subgroup is locally constant.
- `IsFiniteLaurentOn.setIntegral_of_isLocallyConstant`: let \(X\) be a
  topological space with a measurable structure in which open sets are
  measurable (`OpensMeasurableSpace`), and \(\mu\) a measure on \(X\) that is
  finite on compact sets (`IsFiniteMeasureOnCompacts`). Let \(\psi\) be a
  locally constant map from \(X\) to functions of \(z\), each value a
  finite Laurent function on \(S\) (`IsFiniteLaurentOn`, module
  `Langlands.Covering.KazhdanPatterson.KPLaurentFunctions`), and \(C\) a
  measurable subset of a compact set. Then
  \(z\mapsto\int_C\psi(x)(z)\,d\mu(x)\) is a finite Laurent function on \(S\).
  Indeed \(\psi\) takes finitely many values on the compact set, and its
  fibres are open, hence measurable. Each fibre meets \(C\) in a set of
  finite measure, so the integral is the finite sum of these values weighted
  by the measures of their fibres in \(C\) (`integral_biUnion_finset`). The
  finiteness hypothesis cannot be dropped. Give a two-point discrete space
  \(\{a,b\}\) the mass \(\infty\) at \(a\) and \(1\) at \(b\), and take
  \(\psi(a)(z)=z-1\) and \(\psi(b)(z)=1\) on \(\mathbb C^\times\). The
  integral is \(1\) at \(z=1\). Elsewhere the integrand is not integrable,
  so its Bochner integral is \(0\) by convention. The resulting function is
  not continuous, so it is not a Laurent function.

## Tails of the valuation

Write \(v\) for the canonical valuation `ValuativeRel.valuation F`.

- `valuationTail Γ`: the set \(\{\xi:\Gamma<v(\xi)\}\);
  `compl_valuationTail`, `isCompact_compl_valuationTail` (its complement is
  a closed ball, hence compact), `measurableSet_valuationTail`,
  `valuationTail_anti`.
- `setIntegral_valuationTail_mul_left`: if \(d\ne0\) and
  \(\varphi(d\eta)=A\,\varphi(\eta)\) on the tail of \(\Gamma\), then the
  integral of \(\varphi\) over the tail of \(v(d)\Gamma\) is
  \(|d|\,A\) times its integral over the tail of \(\Gamma\), for every
  additive Haar measure. Here \(|d|\) is the residue absolute value
  `BaseChange.residueAbsoluteNNReal`; the proof applies the change of
  variables `integral_mul_left_scaling` of the module `KPSimpleIntertwiner`
  to the indicator function of the tail.
- `integral_eq_of_valuationTail_geometric`: if \(\Gamma\le\Gamma'\), \(\varphi\)
  is integrable and the integral over the tail of \(\Gamma'\) is \(\chi\)
  times the integral over the tail of \(\Gamma\), then
  \[
  (1-\chi)\int_F\varphi=(1-\chi)\int_{v\le\Gamma}\varphi
    +\int_{\Gamma<v\le\Gamma'}\varphi .
  \]
- `integral_eq_of_valuationTail_eq_mul`: if the tail integral of \(\Gamma\)
  equals \(\chi\) times itself with \(\chi\ne1\), then it vanishes and
  \(\int_F\varphi\) is the integral over the closed ball \(v\le\Gamma\).

`ord_eq_one_of_isUniformizingElement`: a uniformizing element \(\varpi\) of
the canonical valuation has normalized order one (`FML.ord`). The proof
compares it with an element \(\pi\) of order one, which is uniformizing by
`GeneralLinear.PositiveSpherical.isUniformizingElement_of_ord_eq_one`. The two
values \(v(\varpi)\) and \(v(\pi)\) of the same valuation are integral powers
of each other, say \(v(\varpi)=v(\pi)^m\) and \(v(\pi)=v(\varpi)^{m'}\). Then
\(v(\varpi)^{m'm}=v(\varpi)\) with \(v(\varpi)<1\), so \(m'm=1\). Since
\(v(\pi)<1\) as well, \(m'=1\), and the two values agree. Hence \(\varpi\)
and \(\pi\) have the same normalized order.

## Identities in the cover

- `permutation_inv_conj_transvectionUnit_swap`: conjugation by the permutation
  matrix of \(s\) carries \(1+dE_{k'k}\) to \(1+dE_{kk'}\).
- `kpTransvectionLift_zero` in `KPSimpleBruhatTorus` gives \(\tilde x(0)=1\).
- `exists_leviPreimage_eq_simpleTorusFactor`: for \(\xi\ne0\), the element
  \[
  \tau(\xi)=\tilde x(\xi^{-1})^{-1}\,g^{-1}\,\tilde x(\xi)\,
    \bigl(g\,\tilde x(\xi^{-1})\,g^{-1}\bigr)^{-1}
  \]
  lies in the covered diagonal torus. It lies over
  \(\mathrm{diag}(\dots,-\xi^{-1},\xi,\dots)\) (entries \(k,k'\)), by the
  rank-one Bruhat factorization
  \(s^{-1}x(\xi)=x(\xi^{-1})\,\mathrm{diag}(\dots,-\xi^{-1},\xi,\dots)\,
  \bar x(\xi^{-1})\) of `GeneralLinear.PositiveSpherical.permutation_inv_mul_transvectionUnit`.
  This is the decomposition of \(s^{-1}n\) on p. 64 of the source. The
  lower unipotent factor is written as \(g\tilde x(\xi^{-1})g^{-1}\).
- `sectionMap_diagonalUnits_pow_comm`: the section over
  \(\mathrm{diag}(t^n)\) is central in the covered torus (it is the image of
  `kpTorusPowerSection`).
- `inv_mul_kpTransvectionLift_mul_mulSingle_left`, `_right`: conjugating
  \(\tilde x(d)\) by the section \(b\) over \(\mathrm{diag}(a^n)\) in the place
  \(k\) gives \(\tilde x(a^{-n}d)\); in the place \(k'\), \(\tilde x(a^nd)\).
- `simple_tail_group_identity`: the identity in an arbitrary group that,
  with \(b\) commuting with \(\tau\), rewrites \(g^{-1}(b^{-1}\tilde x(\xi) b)\)
  as a product of a torus element, an upper unipotent element, \(\tau\) and a
  conjugate of \(\tilde x\) by \(g\).
- `kpRootDiagonal_pow_comp_simpleReflection`: \(s\) inverts the \(n\)-th power
  of the coroot \(e_k-e_{k'}\) at \(a\) (`kpRootDiagonal`).
- `kpTorusHalfModulus_kpTorusPowerSection_rootDiagonal`: the half modulus
  \(\delta^{1/2}\) at the section \(\beta_a\) over the \(n\)-th power of that
  coroot is \(|a|^n\). It follows from `kpTorusHalfModulus_eq_mul` of the
  module `KPSimpleIntertwiner`: since \(g^{-1}\beta_a g\) lies over the
  inverse matrix, \(\delta^{1/2}(\beta_a)=\delta^{1/2}(\beta_a)^{-1}|a|^{2n}\).
- `KPPrincipalSeriesCharacter.scalarValue_simple_tail`: suppose the scalar
  function satisfies
  \(S_v(y\,g\tilde x(d)g^{-1}x)=S_v(yx)\) for \(d\) in a set \(W\), and
  \(\xi^{-1},a^n\xi^{-1}\in W\). Then
  \[
  S_v\bigl(g^{-1}\tilde x(a^{-n}\xi)x\bigr)
    =\delta^{1/2}(\beta_a)\,\omega^n_{kk'}(a)\,
      S_v\bigl(g^{-1}\tilde x(\xi)x\bigr),
  \]
  where \(\omega^n_{kk'}\) is the root power character
  `kpRootPowerCharacter` of the central character of \(Q\). Both sides
  reduce to \(S_v(\tau(\xi)x)\) by the identities above, the left
  covariance of \(S_v\) under the torus and its invariance under the lifted
  upper unipotent group.
- `exists_valuation_lt_conj_mem`: for an open subgroup \(K\) and \(x\), there
  is \(\gamma_0\ne0\) with \(x^{-1}g\tilde x(d)g^{-1}x\in K\) whenever
  \(v(d)<\gamma_0\), by continuity of \(\tilde x\) and the basis of
  neighbourhoods of \(0\) in the valuative topology.
- `KPPrincipalSeriesCharacter.setIntegral_valuationTail_simple`: if the
  invariance above holds for all \(d\) with \(v(d)<\gamma_0\) and
  \(v(a)\le1\), then the integral of \(\xi\mapsto S_v(g^{-1}\tilde x(\xi)x)\)
  over the tail of \(v(a^{-n})\gamma_0^{-1}\) is \(\omega^n_{kk'}(a)\) times
  its integral over the tail of \(\gamma_0^{-1}\). This combines the two
  previous results with `setIntegral_valuationTail_mul_left`; the factors
  \(|a^{-n}|\) and \(\delta^{1/2}(\beta_a)=|a|^n\) cancel.

## The rank-one Laurent dependence

In this section \(\varpi\) is a uniformizing element and the notation
\(\mathcal T\,P\,z\) stands for the unramified twist
`KPPrincipalSeriesCharacter.unramifiedTwist` \(P_z\).

- `KPPrincipalSeriesCharacter.isFiniteLaurentOn_simpleScalar`: for every
  additive Haar measure on \(F\), every vector \(f\) of the principal series
  of \(P\) and every \(x\), the function
  \[
  z\mapsto \mathrm{kpInverseTateFactor}\bigl(\varpi,\omega^n_{z,kk'}\bigr)\cdot
    \mathrm{simpleScalar}(P_z,S_zf,x)
  \]
  is a finite Laurent function on the region
  \(\{z:|\omega^n_{z,kk'}(\varpi)|<1\}\). Here \(\omega^n_{z,kk'}\) is the root
  power character of the central character of \(P_z\) and \(S_z\) is
  `KPPrincipalSeriesCharacter.unramifiedSectionEquiv`.

  Proof. The scalar function of \(S_zf\) is \(\Phi_z\cdot S_f\), with
  \(\Phi_z\) the unramified multiplier
  (`unramifiedSectionEquiv_scalarValue`). Take an open subgroup \(K\) fixing
  \(S_f\) on the right inside the preimage of \(\mathrm{GL}_{m+1}(\mathcal O)\),
  so that \(\Phi_z S_f\) is right \(K\)-invariant for every \(z\), and take
  \(\gamma_0\) for \(K\) and \(x\) by `exists_valuation_lt_conj_mem`. The
  integrand \(\xi\mapsto\Phi_z S_f(g^{-1}\tilde x(\xi)x)\) is locally constant
  in \(\xi\), with values Laurent monomials in \(z\) times constants (the
  Iwasawa exponent of the projection). On the region it is integrable by
  `integrable_simpleScalar` of `KPSimpleIntertwiner`, since there the root
  value of the exponent character is below one
  (`norm_kpRootPowerCharacter`, `rootValue_exponentCharacter_simple`). Put
  \(\Gamma=\gamma_0^{-1}\).
  - If the root power character of \(P\) is unramified, so is that of \(P_z\)
    (`kpRootPowerCharacter_unramifiedTwist`), and the reciprocal Euler
    factor is \(1-\omega^n_{z,kk'}(\varpi)\). The tail of
    \(\Gamma'=v(\varpi^{-n})\Gamma\) is \(\omega^n_{z,kk'}(\varpi)\) times the
    tail of \(\Gamma\), so `integral_eq_of_valuationTail_geometric` writes the
    product as \((1-\omega^n_{z,kk'}(\varpi))\) times the integral over the
    ball \(v\le\Gamma\) plus the integral over the annulus
    \(\Gamma<v\le\Gamma'\). Both sets have compact closure, so both integrals
    are finite Laurent functions, and so is the reciprocal Euler factor by
    `kpRootEulerFactorPolynomial_eval`.
  - Otherwise pick a unit \(u\) with \(\omega^n_{kk'}(u)\ne1\). Its value does
    not depend on \(z\), and \(v(u^{-n})=1\), so the tail of \(\Gamma\) is
    \(\omega^n_{kk'}(u)\) times itself and
    `integral_eq_of_valuationTail_eq_mul` reduces the integral to the ball;
    the reciprocal Euler factor is the polynomial of
    `kpRootEulerFactorPolynomial` in this case as well.

## The coordinate measure

- `KPPrincipalSeriesCharacter.integral_kpInversionMeasure_simple`: for the
  simple reflection, the integral over the lifted inversion subgroup with the
  coordinate measure `kpInversionMeasure` (module
  `Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates`) is
  `simpleScalar`. The single root coordinate is transported by
  `measurePreserving_funUnique` and `kpInversionLift_simpleReflection`.

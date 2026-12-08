# Detection of the exceptional residue by its Borel constant term

This module proves that the residue \(\theta(\cdot, f)\) of the Eisenstein
series at an exceptional quasicharacter \(\omega\) vanishes as soon as its
constant term along the Borel subgroup vanishes. The sources play the
following roles.

- Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984,
  §II.1, p. 114) identify the Borel constant term of \(\theta(\cdot, f)\) with
  the normalized long intertwining operator \(\tilde I_{w_0}(f, \omega)\),
  using the constant term formula of their Proposition II.1.2 (p. 110).
- Their proof of Theorem II.2.1 (§II.2, p. 118) compares the kernels of
  \(\theta\) and \(\tilde I_{w_0}\) through the inner product formula of their
  Theorem II.1.4 (p. 114).
- The page of `KPExceptionalGlobalKernelStatement` proposes another argument
  for the implication \(\tilde I_{w_0}(f, \omega) = 0 \Rightarrow
  \theta(\cdot, f) = 0\): through the cuspidal components along the standard
  parabolic subgroups and Mœglin–Waldspurger, Proposition I.3.4.

This module takes a third route, on the cover given by a restricted-product
cocycle: it writes the residue as a finite combination of derivatives of a
regularized Eisenstein family and applies the detection proposition
`KPEisensteinConstantTermDetectionStatement`. Combined with the constant term
identity, the result gives the implication \(\tilde I_{w_0}(f, \omega) = 0
\Rightarrow \theta(\cdot, f) = 0\) of `KPExceptionalGlobalKernelStatement`.

The proposition is `KPExceptionalResidueConstantTermDetection`, proved by
`kpExceptionalResidueConstantTermDetection`.

## The statement

`KPExceptionalResidueConstantTermDetection D c hOpen hπ hA σ hσ ε` (for a
finite coefficient group `A`) assumes

- `KPExceptionalConstantTermHolomorphyProperties`: at an exceptional point,
  for every analytic \(C\) with \(C(\nu) = (\prod_{i<j}
  \Lambda_{ij}(n(\nu_i - \nu_j)))^{-1}\) near \(0\) wherever the factors are
  analytic, there is a neighbourhood \(W\) of \(0\) such that for every
  \(g\) the function \(\nu \mapsto C(\nu)\, \mathrm{CT}_B(E(\nu, f))(g)\)
  agrees on \(W \cap U\) with a function holomorphic on \(W\);
- `KPEisensteinLocalRegularizationStatement`: for every \(f\) and every point
  \(\nu_1\) there are an open neighbourhood \(W\) of \(\nu_1\), a scalar \(d\)
  holomorphic on \(W\) and nonzero at points arbitrarily close to \(\nu_1\),
  and a family \(G\), holomorphic in \(\nu\) on \(W\), with
  \(d(\nu)\, E(\nu, f)(g) = G(\nu)(g)\) for \(\nu \in W \cap U\), whose
  derivatives along complex lines at points of \(W\) are smooth metaplectic
  forms, and whose Borel constant term is holomorphic on \(W\) and commutes
  with these derivatives;
- `KPEisensteinConstantTermDetectionStatement`: a finite combination of such
  derivatives of \(G\) whose Borel constant terms combine to zero is zero.

The two global statements apply to every such cover with finite coefficient
group, and all three premises apply to every family `Eis` and open set `U`
with the defining properties of the continued Eisenstein series. The
proposition then takes the following data. The quasicharacter \(\omega\) of
`kpPowerCenterPreimage D c` extends \(\varepsilon\) and is admissible
(`IsKPEisensteinCharacter`), has real exponent \(l\)
(`IsKPEisensteinExponent`) and is exceptional
(`IsKPAdelicExceptionalCharacter`); \(\chi_{ij}\) are its root characters and
\(\Lambda_{ij}\) their completed L-functions (Tate's normalization). For every
\(\nu\) such that \(l + \mathrm{Re}\,\nu - \rho\) lies in the open dominant
chamber, \(\rho\) the half-sum of the positive roots, that is
\(l_i + \mathrm{Re}\,\nu_i - l_{i+1} - \mathrm{Re}\,\nu_{i+1} > 1\) for every
consecutive pair (`IsKPEisensteinDominant`), every \(f \in \mathcal F_0(\omega)\) and every flat
family \(F\) through \(f\), `Eis ν f` is the Eisenstein series of \(F(\nu)\).
For every \(f\) and \(g\), \(\nu \mapsto\) `Eis ν f g` is meromorphic on all of
\(\mathbb C^r\) with domain of holomorphy `U` (`IsMeromorphicOn`); so `U` is
an open dense set, the same for all \(f\) and \(g\). Finally `θ` is a residue
of `Eis` (`IsKPExceptionalResidue`) and
`f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω`. The conclusion is: if
`borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f) = 0`,
then `θ f = 0`. The residue normalizes by the inverse of the product of the
\(\Lambda_{ij}\). The product of the completed L-functions in the
normalization of Kazhdan and Patterson is \(\pi^{r_2 r(r-1)/2}\) times the
product in Tate's normalization (\(r_2\) the number of complex places), so
their residue is \(\pi^{-r_2 r(r-1)/2}\) times `θ f`. The implication is
invariant under this nonzero rescaling.

## Linearity of the constant term

`borelConstantTerm_sum_mul`: for a continuous lift \(l\) of the adelic upper
unitriangular group compatible with the lift family and with the rational
splitting, and a covolume-one Haar measure on \(\mathbb A_K\),
\[
  \mathrm{CT}_B\Bigl(\sum_{i<N} b_i \varphi_i\Bigr)(g)
    = \sum_{i<N} b_i\, \mathrm{CT}_B(\varphi_i)(g)
\]
for continuous \(\varphi_i\) left invariant under the rational upper
unitriangular matrices. Each side is the continuous linear form
`borelDomainAverage` evaluated on a continuous function
(`borelConstantTerm_eq_borelDomainAverage`).

## The proof

`kpExceptionalResidueConstantTermDetection` follows the proof of
`kpEisensteinConstantTermPrinciple_of_inputs` and keeps the expansion in
derivatives that it produces.

1. `IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor` gives
   \(C\), analytic at \(0\), equal to \((\prod_{i<j}\Lambda_{ij})^{-1}\) near
   \(0\) where the factors are analytic. The constant term holomorphy
   hypothesis gives \(C \cdot \mathrm{CT}_B(E) = H_c\) holomorphic, and the
   regularization at \(0\) gives \(d\) and \(G\).
2. On a ball \(B\) around \(0\), \(C \cdot \mathrm{CT}_B(G) = d \cdot H_c\):
   on \(B \cap U\) because \(G = d \cdot E\) and the constant term commutes
   with scalars (`borelConstantTerm_const_mul`), and on \(B\) by continuity,
   since \(U\) is dense.
3. `exists_lineJet_division` with \(a = C\) and \(p = d\) (the jet detection
   hypothesis is the detection statement, through the commutation of the
   constant term with derivatives) gives a neighbourhood \(W\) of \(0\), a
   holomorphic family \(H\) with \(d \cdot H = C \cdot G\) on \(W\), and one
   direction \(e\) such that for each \(\nu \in W\) there are a cutoff \(N\)
   and coefficients \(b_i\), depending on \(\nu\), with \(H(\nu)(x) =
   \sum_{i<N} b_i\, \partial_e^i G(\nu)(x)\) for every \(x\) (`lineJet`). Step
   5 uses this expansion at \(\nu = 0\). (A single cutoff and set of
   coefficients for all \(\nu \in W\) does not exist in general.)
4. \(\theta f = H(0)\). Let \(O\) be the set of points of a small ball around
   \(0\) that lie in \(U\) and at which every \(\Lambda_{ij}\) is analytic at
   \(n(\nu_i - \nu_j)\); it is open, and \(0\) lies in its closure
   (`isOpen_setOf_forall_analyticAt_affine`,
   `dense_setOf_forall_analyticAt_affine`). The points of \(O\) where
   \(d \ne 0\) are dense in \(O\) (`subset_closure_inter_ne_zero`), so \(0\) is
   in their closure. There \(H(\nu) = C(\nu) E(\nu, f) =
   (\prod\Lambda)^{-1} E(\nu, f)\), whose limit is \(\theta f\), while \(H\) is
   continuous at \(0\).
5. The functions \(\partial_e^i G(0)\) are smooth metaplectic forms, hence
   continuous and left invariant under the rational points. By
   `borelConstantTerm_sum_mul`, \(\sum_i b_i\, \mathrm{CT}_B(\partial_e^i
   G(0)) = \mathrm{CT}_B(\theta f) = 0\), and the detection statement gives
   \(\theta f = \sum_i b_i\, \partial_e^i G(0) = 0\).

The proposition takes the three analytic statements above as hypotheses; this
file does not prove them.

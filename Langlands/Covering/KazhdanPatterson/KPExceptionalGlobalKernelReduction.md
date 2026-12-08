# The global step of Theorem II.2.1 of Kazhdan and Patterson, from analytic inputs

Let \(\omega\) be an exceptional quasicharacter and \(\theta(\cdot, f)\) the
residue of the Eisenstein series at \(\omega\). Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.1, p. 114) define the
normalized long intertwining operator \(\tilde I_{w_0}(f, \omega)\) as a
limit and show that the Borel constant term of \(\theta(\cdot, f)\) is
\(\tilde I_{w_0}(f, \omega)\), using the constant term formula of their
Proposition II.1.2 (p. 110). Their proof of Theorem II.2.1 (§II.2, p. 118),
the restricted tensor product decomposition of the residual representation,
invokes the inner product formula of their Theorem II.1.4 (p. 114).

The Library's global kernel comparison, `KPExceptionalGlobalKernelProperties`
and, for the cover built from the Hilbert symbol,
`KPExceptionalGlobalKernelStatement`, consists of four clauses: the
normalized long intertwining operator \(\tilde I\) exists; the Borel constant
term of \(\theta f\) is \(\tilde I f\); \(\tilde I\) commutes with right
translation; and \(\theta f = 0\) exactly when \(\tilde I f = 0\). See the
page of `KPExceptionalGlobalKernelStatement` for the precise reading,
including the normalization of the completed L-functions. The modules used
here prove the last two clauses through the principle of the constant term
and the detection statement (steps 3 and 4 below), not through the inner
product formula.

This module derives the four clauses from seven Library statements about the
continued Eisenstein series and the continued intertwining integrals. It only
assembles results proved in other modules; it adds no new analysis.

## The statements

### On a given cover

`KPExceptionalGlobalKernelReduction D c hOpen hπ hA σ hσ ε μ` concerns the
cover of \(\mathrm{GL}_r(\mathbb A_K)\) given by a restricted-product cocycle
`D` with a finite coefficient group `A` (`[Finite A]`), the lift `σ` of the
rational points, the character `ε` of `A` and a measure `μ` on
\(\mathbb A_K\). It states that the following hypotheses together imply
`KPExceptionalGlobalKernelProperties D c hOpen hπ hA σ hσ ε μ`.

- `KPEisensteinUniformHolomorphyProperties`. Of its clauses, two are used
  here. First, for \(\nu \in U\) the continued Eisenstein series
  `Eis ν f` is continuous and left invariant under \(\sigma(\mathrm{GL}_r(K))\).
  Second, if \(\omega\) is exceptional and a map `θ` satisfying
  `IsKPExceptionalResidue` for `Eis` is supplied, then the normalized series
  \(\bigl(\prod_{i<j}\Lambda_{ij}(n(\nu_i - \nu_j))\bigr)^{-1}\,
  \mathrm{Eis}(\nu, f)(g)\) is locally uniformly holomorphic at \(0\)
  (`IsLocallyUniformHolomorphicAt`): near \(0\) it agrees with a function
  holomorphic in \(\nu\) and bounded uniformly for \(g\) in compact sets. The
  agreement holds only at the points \(\nu \in U\) at which every
  \(\Lambda_{ij}\) is analytic at \(n(\nu_i - \nu_j)\).
- `KPContinuedConstantTermProperties` (the continued constant term formula),
- `KPNormalizedIntertwiningHolomorphyProperties` (near each point of the
  closed positive chamber, \(\prod_{\alpha\in N(w)}\Lambda_\alpha(1 +
  z_\alpha)\, M_w = \prod_{\alpha\in N(w)}\Lambda_\alpha(z_\alpha)\, h\) with
  \(h\) holomorphic, at the points of the domain of holomorphy of the
  continued intertwining integral \(M_w\) where all these factors are
  analytic; \(z_{ij} = n(\nu_i - \nu_j)\) and \(N(w)\) is the set of
  inversions of \(w\)),
- `KPExceptionalConstantTermHolomorphyProperties` (for exceptional \(\omega\):
  if \(C\) is holomorphic at
  \(0\) and equals \((\prod_{i<j}\Lambda_{ij}(z_{ij}))^{-1}\) at the nearby
  points where every \(\Lambda_{ij}\) is analytic at \(z_{ij}\), then
  \(C(\nu)\) times the Borel constant term of the continued series agrees on
  \(W \cap U\) with a function holomorphic on a neighbourhood \(W\) of
  \(0\)),
- `KPEisensteinLimitEquivarianceProperties` (normalized limits of the
  continued series at points of the open positive chamber are equivariant
  under right translation),
- `KPEisensteinLocalRegularizationStatement.{u, w}` and
  `KPEisensteinConstantTermDetectionStatement.{u, w}` (a local regularization
  of the continued series, and detection of the regularized family and its
  derivatives by their Borel constant terms), which are statements about all
  such covers,
- `IsCovolumeOneAdeleHaar μ` (\(\mu\) is an additive Haar measure with
  \(\mathrm{vol}(\mathbb A_K / K) = 1\)).

It is proved by `kpExceptionalGlobalKernelReduction`.

### For the cover built from the Hilbert symbol

`KPExceptionalGlobalKernelFromInputs.{u}` is the implication from the global
statements

- `KPEisensteinUniformHolomorphyStatement.{u}`,
- `KPContinuedConstantTermStatement.{u}`,
- `KPNormalizedIntertwiningHolomorphyStatement.{u}`,
- `KPExceptionalConstantTermHolomorphyStatement.{u}`,
- `KPEisensteinLimitEquivarianceStatement.{u}`,
- `KPEisensteinLocalRegularizationStatement.{u, u}`,
- `KPEisensteinConstantTermDetectionStatement.{u, u}`

to `KPExceptionalGlobalKernelStatement.{u}`. The first five assert the
corresponding properties for the cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with the
lift `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every injective
character `ε` of \(\mu_n(K)\); the last two are taken at the universe of `K`,
because the coefficient group there is \(\mu_n(K)\). It is proved by
`kpExceptionalGlobalKernelFromInputs`.

## The proof

`kpExceptionalGlobalKernelReduction` takes the data of
`KPExceptionalGlobalKernelProperties`: the exceptional \(\omega\) with
exponent \(l\), root characters \(\chi\) and completed L-functions
\(\Lambda\), and families `Eis` and `Iw` with domain `U` that agree with the
Eisenstein series and the long intertwining integral (divided by the height
character) where \(l + \mathrm{Re}\,\nu - \rho\) lies in the open dominant
chamber (`IsKPEisensteinDominant`: \(l_i + \mathrm{Re}\,\nu_i - l_{i+1} -
\mathrm{Re}\,\nu_{i+1} > 1\) for consecutive indices) and are meromorphic on
all of \(\mathbb C^r\) with domain of holomorphy `U`.

1. **Existence of \(\tilde I\).** `kpExceptionalLongIntertwiningLimit` (module
   `KPExceptionalLongIntertwiningLimit`) applied to the intertwining part of
   the hypotheses, with `KPNormalizedIntertwiningHolomorphyProperties` and the
   covolume-one measure, gives a residue \(\tilde I\) of `Iw`.
2. **Constant term.** For residues \(\theta\) of `Eis` and \(\tilde I\) of
   `Iw`, `kpExceptionalConstantTermIdentity` (module
   `KPExceptionalConstantTermIdentity`), with the uniform holomorphy, the
   continued constant term formula, the normalized intertwining holomorphy
   and the measure, gives
   \(\mathrm{CT}_B(\theta f) = \tilde I f\) for every
   \(f \in \mathcal F_0(\omega)\).
3. **Equivariance and \(\theta f = 0 \Rightarrow \tilde I f = 0\).**
   `kpEisensteinConstantTermPrinciple_of_inputs` turns the local
   regularization and detection statements into the principle of the
   constant term, `KPEisensteinConstantTermPrincipleStatement`.
   `kpExceptionalLongResidueEquivariance` (module
   `KPExceptionalLongResidueEquivariance`), given this principle, the
   constant-term holomorphy, the limit equivariance, the Eisenstein part of the
   hypotheses and the identity of step 2, gives that \(\tilde I\) commutes
   with right translation and that \(\theta f = 0\) implies
   \(\tilde I f = 0\).
4. **\(\tilde I f = 0 \Rightarrow \theta f = 0\).** If \(\tilde I f = 0\),
   step 2 gives \(\mathrm{CT}_B(\theta f) = 0\), and
   `kpExceptionalResidueConstantTermDetection` (module
   `KPExceptionalResidueConstantTermDetection`), with the constant-term
   holomorphy and the regularization and detection statements, gives
   \(\theta f = 0\).

`kpExceptionalGlobalKernelFromInputs` introduces the data of
`KPExceptionalGlobalKernelStatement`, specializes the five global statements
to that cover, `ε` and its injectivity, and applies
`kpExceptionalGlobalKernelReduction`. The coefficient group
`rootsOfUnity n K` is finite, so the instance `[Finite A]` is found
automatically.

The seven analytic statements are hypotheses here; this module does not prove
them. Together with proofs of them, `kpExceptionalGlobalKernelFromInputs`
gives `KPExceptionalGlobalKernelStatement`.

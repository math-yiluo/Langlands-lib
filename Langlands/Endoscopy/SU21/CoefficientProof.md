# Proof of the meromorphic local coefficient for SU(2,1)

The module `Langlands.Endoscopy.SU21.CoefficientProof` proves
`Langlands.Endoscopy.SU21.CoefficientStatement` as the theorem
`Langlands.Endoscopy.SU21.coefficientStatement`, in the universes of the
statement. The statement is Proposition 2.7.4 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §2.7, pp. 60–62 (registered source
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`), in the
meromorphic form described in `Coefficient.md`.

The source computes both sides on one test section for parameters in a strip
and leaves the passage to all sections and all parameters to meromorphic
continuation. The Lean proof makes this passage explicit. It uses the
pointwise identity on the strip $0<\Re s<1/2$ for every induced vector,
which is `CoefficientStripStatement`, and continues it along entire sections
by the identity theorem.

## Inputs

Write $\Omega_u=$ `regularWhittaker ψE dz dy u` for a shift $u$ with
$\psi_E(u)\ne1$, $W=$ `whittaker ψE dz dy` for the iterated Whittaker
integral and $J=$ `intertwine dz dy` for the intertwining integral.

* `CoefficientStripStatement`, proved by `coefficientStrip`
  (`Langlands.Endoscopy.SU21.CoefficientStripProof`): for $0<\Re s<1/2$, every $u$ with
  $\psi_E(u)\ne1$ and every $v\in I(s,\chi,\mu)$,
  $C(s)\,\Omega_u(Jv)=W(v)$, where $C$ is `coefficientFactor` at
  $\eta$, $\chi|_{F^\times}$ and `inducingChar χ μ`.
* `EntireSectionStatement`, proved by `entireSection`
  (`Langlands.Endoscopy.SU21.EntireSectionProof`), used for $(\chi,\mu)$ and
  for the reflected pair $({}^c\chi^{-1},\mu)$: every induced vector lies on an
  entire section, $s\mapsto\Omega_u(f_s)$ is entire on every entire section
  $f$, and $\Omega_u(f_s)=W(f_s)$ for $\Re s>0$.
* `IntertwiningContinuationStatement`, proved by `intertwiningContinuation`
  (`Langlands.Endoscopy.SU21.IntertwiningContinuationProof`): one entire
  denominator $d_0$ such that every entire section has a numerator $j$ with
  `IsContinuedImage dz dy χ μ f d₀ j`.
* `whittakerStatement` (`Langlands.Endoscopy.SU21.WhittakerProof`): at each
  parameter there is a vector of the induced space on which the Whittaker
  functional, and hence every $\Omega_u$, is nonzero.
* `NormInduction.meromorphicOn_tateGamma`
  (`Langlands.Endoscopy.SU21.GammaInductionProof`): every `tateGamma` is
  meromorphic on $\mathbf C$, from its Euler and epsilon expressions.
* `GenericIntertwining.LocalCoefficientGerm.continueOn` and
  `GenericIntertwining.LocalCoefficientGerm.unique`.

## Auxiliary lemmas (namespace `CoefficientContinuation`)

* `whittaker_smul`, `regularWhittaker_smul`: $W(zf)=zW(f)$ and
  $\Omega_u(zf)=z\,\Omega_u(f)$ for every function $f$ on the group and
  $z\in\mathbf C$. The integrals are pulled through the scalar with
  `integral_const_mul`, so no integrability is needed; right translation
  commutes with scalars by definition.
* `norm_reflected`: ${}^c\chi^{-1}=\chi^{-1}\circ(\,\bar{\ }\,)$ is unitary when
  $\chi$ is.
* `exists_ne_one`: a nontrivial unitary additive character has a point
  $u$ with $\psi_E(u)\ne1$.

## The coefficient property: `isLocalCoefficient_of_strip`

This lemma works over any quadratic extension of characteristic-zero
nonarchimedean local fields. It assumes `EntireSectionStatement` and
`IntertwiningContinuationStatement`, a meromorphic $C$ and the strip identity
above, and concludes `IsLocalCoefficient ψE dx dy χ μ C`.

1. Meromorphy of $C$ and the entire lifts through every vector are
   hypotheses. For an entire section $f$, the common denominator $d_0$ and its
   numerator give the required pair $(d_0,j)$.
2. Let $(d,j)$ be any pair with `IsContinuedImage` and $\psi_E(u)\ne1$. The
   family $t\mapsto j_{-t}$ is an entire section for the reflected pair, so
   $t\mapsto\Omega_u(j_{-t})$ is entire, and so is $s\mapsto\Omega_u(j_s)$
   after composing with $s\mapsto -s$. Since $d$ is entire,
   $B(s)=\Omega_u(j_s)/d(s)$ is meromorphic on $\mathbf C$.
3. On the open strip $S=\{0<\Re s<1/2\}$, `IsContinuedImage` gives
   $d(s)\ne0$ and $j_s=d(s)\,J f_s$. By `regularWhittaker_smul`,
   $B(s)=\Omega_u(Jf_s)$. The strip identity and the comparison
   $\Omega_u(f_s)=W(f_s)$ give
   $$C(s)\,B(s)=W(f_s)=\Omega_u(f_s)\qquad(s\in S).$$
   Since $S$ is open, this holds on a neighbourhood of $1/4$, so
   `LocalCoefficientGerm C (Ω_u ∘ f) B (1/4)` holds.
4. $C$, $B$ and the entire function $s\mapsto\Omega_u(f_s)$ are meromorphic
   on the connected set $\mathbf C$. `LocalCoefficientGerm.continueOn`
   moves the germ identity from $1/4$ to every $z\in\mathbf C$.

## Uniqueness: `eventuallyEq_of_isLocalCoefficient`

Assume `EntireSectionStatement`, and let $C$ and $D$ both satisfy
`IsLocalCoefficient`. Fix $u$ with $\psi_E(u)\ne1$. By `whittakerStatement`
at the parameter $1$ there is $v\in I(1,\chi,\mu)$ with $\Omega_u(v)\ne0$; the
statement identifies its functional with $\Omega_u$ on the induced space. The
lifting clause of the property of $C$ gives an entire section $f$ with
$f_1=v$. The function $A(s)=\Omega_u(f_s)$ is entire. At any $z$ it either
vanishes near $z$ or is nonzero on a punctured neighbourhood of $z$
(`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`). In the first case
the identity theorem
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) gives
$A(1)=0$, a contradiction. The property of $D$ gives a pair $(d,j)$ for $f$.
Both properties then give the germ identities for $C$ and $D$ with the same
$A$ and $B$ at $z$, and `LocalCoefficientGerm.unique` gives
$D=C$ on a punctured neighbourhood of $z$.

## The main theorem: `coefficientStatement`

After fixing the topologies, valuations, local-field structures, Borel
measurable structures and characteristic-zero instances exactly as in the
statement, the proof introduces the data. It obtains:

* the strip identity from `coefficientStrip` with $c=C(s)$, using the
  reverse direction of its characterization;
* `entireSection` and `intertwiningContinuation` for the underlying fields;
* meromorphy of
  $C(s)=\lambda^{-1}\gamma_E(s,\kappa,\psi_E)\gamma_F(2s,\xi\eta,\psi)$ from
  `meromorphicOn_tateGamma` for both factors, the second composed with the
  entire map $s\mapsto2s$ (`MeromorphicAt.comp_analyticAt`); the constant
  $\lambda^{-1}$ is meromorphic.

`isLocalCoefficient_of_strip` then gives the coefficient property for $C$, and
`eventuallyEq_of_isLocalCoefficient` gives the uniqueness clause. The proof
does not use the self-duality of the measures or the norm-sign hypothesis
except through `CoefficientStripStatement`.

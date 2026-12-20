# The opposite pinning on split SL₂

AGIKMS v3 (arXiv:2410.13504v3), §2.6, pp. 48–51, compares two corrected
products of $\lambda$-factors and gamma factors. For split $\mathrm{SL}_2$
over a $p$-adic field $F$ the comparison is the one stated by
`ShahidiStatement` in `Langlands.Endoscopy.SL2Shahidi`: with the
representative $w^{\rm Sh}=w^{-1}$ of the opposite pinning and the character
$\psi'(x)=\psi(-x)$, both corrected products equal
$\chi(-1)\gamma(s,\chi,\psi)$, and this function is the local coefficient
of the changed intertwining operator (§2.7, pp. 55–59, Prop. 2.7.3, in the
normalization of `Langlands.Endoscopy.SL2Coefficient`).

The theorem `shahidiStatement_of` proves `ShahidiStatement F T` from two
hypotheses: `ContinuationStatement F T` (module
`Langlands.Endoscopy.SL2Continuation`: the continued intertwiner agrees with
the convergent integral for $\operatorname{Re}s>0$) and
`CoefficientStatement F T` (module `Langlands.Endoscopy.SL2Coefficient`:
$\gamma(s,\chi,\psi)$ is the local coefficient on the strip
$0<\operatorname{Re}s<1$, it is meromorphic, it satisfies the identity on
families on a punctured neighbourhood of each point, and it is the unique
such function up to equality on a punctured neighbourhood of each point).

The theorem `shahidiStatement` proves `ShahidiStatement F T` for every
$p$-adic field `F : PadicField p` and every `T : F.TopologicalData`, by
applying `shahidiStatement_of` to the Library theorems `continuation`
(module `Langlands.Endoscopy.SL2ContinuationProof`) and `coefficient`
(module `Langlands.Endoscopy.SL2CoefficientProof`), which prove the two
hypotheses.

## Auxiliary lemmas

- `nnrealUnits_neg_one`: every homomorphism $K^\times\to\mathbb R_{>0}^\times$
  is $1$ at $-1$, since its value there is a positive real with square $1$.
- `sl2Upper_zero`: $n(0)=1$.
- `quasicharacter_neg_one_mul_self`: $\chi(-1)^2=\chi(1)=1$.
- `IsSection.neg_one_mul`: a section $f$ of the normalized induced space
  satisfies $f(m(-1)g)=\chi(-1)f(g)$. This is the defining transformation law
  of the section at the Borel element $m(-1)n(0)$; the modulus character and
  the power $|\cdot|^s$ both factor through homomorphisms to positive reals
  and are therefore $1$ at $-1$.
- `absPower_neg_one`: $|-1|^z=1$.
- `shahidiJ_eq`: for a section $f$,
  $J^{\rm Sh}f=\chi(-1)\,Jf$. The chart identity `shahidi_chart`,
  $(w^{\rm Sh})^{-1}n(x)=m(-1)w^{-1}n(x)$, turns the integrand of
  `shahidiJ` into the integrand of `intertwine` translated by $m(-1)$, and
  `IsSection.neg_one_mul` pulls out the constant $\chi(-1)$.
- `stableOmega_smul`: the stabilized Jacquet functional `stableOmega` is
  homogeneous, $\Omega(cf)=c\,\Omega(f)$. By definition $\Omega(f)$ is the
  integral over the chart, against $\psi(-b)$, of the difference
  $g\mapsto f(g)-f(g\,n(t))$ (for a fixed shift $t$), divided by the
  constant $1-\psi(t)$. The difference for $cf$ is $c$
  times the difference for $f$, and `integral_const_mul` pulls $c$ out of the
  integral. No integrability is needed, and the integral is never split into
  two integrals.
- `scaledHaar_neg_one`: rescaling a Haar measure by $|-1|^{1/2}=1$ leaves it
  unchanged (`scaledHaar_measure` and `nnrealUnits_neg_one`).
- `splitLambda_eq_one`: `splitLambda T ψ μ` is a ratio of the centred
  trivial-character constant to itself; this constant is an epsilon factor,
  which is nonzero by `PadicAbelian.epsilon_ne_zero`, so the ratio is $1$.

## Proof of `shahidiStatement_of`

Fix a unitary character $\chi$, a character $\psi$ and a measure $\mu$
self-dual for $\psi$, and put $\psi'=\psi(-\,\cdot)$.

1. $\psi'(-t)=\psi(t)$ is immediate from the definition of `scale`.
2. $\mu$ is self-dual for $\psi'$: `TateRecovery.scaledHaar_isSelfDual` with
   $a=-1$ gives self-duality for the rescaled measure, which is $\mu$ by
   `scaledHaar_neg_one`.
3. Both values of `splitLambda` are $1$ by `splitLambda_eq_one`, so the two
   corrected products $S_1,S_2$ coincide.
4. `TateRecovery.tateGamma_scale` with $a=-1$, together with
   `scaledHaar_neg_one` and `absPower_neg_one`, gives
   $\gamma(s,\chi,\psi')=\chi(-1)\gamma(s,\chi,\psi)$; hence
   $S_1(s)=\chi(-1)\gamma(s,\chi,\psi)$.
5. For $\operatorname{Re}s>0$ and a section $f$: $J^{\rm Sh}f=\chi(-1)Jf$ by
   `shahidiJ_eq`; the continued operator $\chi(-1)\,J(s)f$ equals
   $J^{\rm Sh}f$ because `ContinuationStatement` identifies $J(s)f$ with the
   integral $Jf$. If moreover $\operatorname{Re}s<1$, then
   $$S_1(s)\,\Omega(J^{\rm Sh}f)=\chi(-1)^2\,\gamma(s,\chi,\psi)\,\Omega(Jf)
   =\omega(f)$$
   by `stableOmega_smul`, $\chi(-1)^2=1$ and the strip identity of
   `CoefficientStatement`.
6. $S_1=\chi(-1)\gamma(\cdot,\chi,\psi)$ is meromorphic on $\mathbb C$, as a
   constant times the meromorphic function given by `CoefficientStatement`.
7. For a family $f$, on a punctured neighbourhood of each point
   $S_1(s)\,\Omega(\chi(-1)J(s)f(s))=\chi(-1)^2\gamma(s)\,\Omega(J(s)f(s))
   =\Omega(f(s))$ by the family identity of `CoefficientStatement`.
8. Uniqueness: if a meromorphic $C$ satisfies the family identity for the
   operator $\chi(-1)J(s)$, then $\chi(-1)C$ is a local coefficient for $J(s)$
   in the sense of `IsLocalCoefficient` (again by `stableOmega_smul`). The
   uniqueness clause of `CoefficientStatement` gives
   $\chi(-1)C=\gamma(\cdot,\chi,\psi)$ on a punctured neighbourhood of each
   point, and multiplying by $\chi(-1)$ gives $C=S_1$ there.

The argument uses neither the test-vector model of the principal series nor
the Jacquet-functional statement: covariance under $m(-1)$ comes directly from
the definition of sections, and homogeneity of `stableOmega` from its formula.

## Proof of `shahidiStatement`

`shahidiStatement F T` is `shahidiStatement_of T (continuation F T)
(coefficient F T)`. Its statement type is exactly
`ShahidiStatement F T`, with the same parameters `{p : ℕ} [Fact p.Prime]
(F : PadicField p) (T : F.TopologicalData)`.

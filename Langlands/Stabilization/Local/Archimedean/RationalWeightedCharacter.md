# Rational weighted characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.2, printed
pp. 1065–1066, and the first identity of IX.5.4, printed p. 1068 (source
`moeglin-waldspurger-2016-twisted-stabilization-2`). The partially normalized operators and the
scalars \(r\), \(\rho\), \(r^{rat}\) are those of IX.5.1, formalized in
`Langlands.Stabilization.Local.Archimedean.RationalNormalization`.

## The source

Let \(\tilde M\in\mathcal L(\tilde M_0)\), \(\tilde R\) a Levi space of \(\tilde M\) containing
\(\tilde M_0\), \(\tilde\sigma\) an elliptic \(\omega\)-representation of \(\tilde R(\mathbb R)\),
\(\tilde S\in\mathcal P^{\tilde M}(\tilde R)\) and \(\tilde\pi=\mathrm{Ind}^{\tilde M}_{\tilde S}(\tilde\sigma)\).
Fix \(\tilde P\in\mathcal P(\tilde M)\) and let \(\lambda\in\mathcal A^*_{\tilde M,\mathbb C}\). The underlying
representation \(\pi\) of \(M(\mathbb R)\) is in general reducible, but it is a subrepresentation of an
induced representation \(\mathrm{Ind}^M_S(\sigma_{\lambda_0})\) as at the end of IX.5.1, so the
scalars \(r_{P'|P}(\pi_\lambda)\), \(\rho_{P'|P}(\pi_\lambda)\), \(r^{rat}_{P'|P}(\pi_\lambda)\) and the operators
\(J_{P'|P}(\pi_\lambda)\), \(R^{rat}_{P'|P}(\pi_\lambda)=\rho_{P'|P}(\pi_\lambda)^{-1}J_{P'|P}(\pi_\lambda)\) are
defined for \(\tilde P'\in\mathcal P(\tilde M)\). Following Arthur, MW put
\[
\mu_{P'|P}(\pi_\lambda)=r_{P|P'}(\pi_\lambda)^{-1}r_{P'|P}(\pi_\lambda)^{-1}
\]
and, for \(\Lambda\in i\mathcal A^*_{\tilde M}\),
\[
M(\pi_\lambda;\Lambda,\tilde P')=\mu_{P'|P}(\pi_\lambda)^{-1}\mu_{P'|P}(\pi_{\lambda+\Lambda/2})
J_{P'|P}(\pi_\lambda)^{-1}J_{P'|P}(\pi_{\lambda+\Lambda}).
\]
The family \((M(\pi_\lambda;\Lambda,\tilde P'))_{\tilde P'\in\mathcal P(\tilde M)}\) is a
\((\tilde G,\tilde M)\)-family of operators, and \(M^{\tilde G}_{\tilde M}(\pi_\lambda)\) is the operator
deduced from it in the usual way. With
\(\mu^{rat}_{P'|P}(\pi_\lambda)=r^{rat}_{P|P'}(\pi_\lambda)^{-1}r^{rat}_{P'|P}(\pi_\lambda)^{-1}\) MW define
\[
M^{rat}(\pi_\lambda;\Lambda,\tilde P')=\mu^{rat}_{P'|P}(\pi_\lambda)^{-1}\mu^{rat}_{P'|P}(\pi_{\lambda+\Lambda/2})
R^{rat}_{P'|P}(\pi_\lambda)^{-1}R^{rat}_{P'|P}(\pi_{\lambda+\Lambda}).
\]
They state that this is again a \((\tilde G,\tilde M)\)-family, and they write
\(M^{rat,\tilde G}_{\tilde M}(\pi_\lambda)\) for the operator deduced from it. For
\(f\in C^\infty_c(\tilde G(\mathbb R))\) the weighted character and its rational variant are
\[
J^{\tilde G}_{\tilde M}(\tilde\pi_\lambda,f)=\mathrm{trace}\big(M^{\tilde G}_{\tilde M}(\pi_\lambda)
\mathrm{Ind}^{\tilde G}_{\tilde P}(\tilde\pi_\lambda,f)\big),\qquad
J^{rat,\tilde G}_{\tilde M}(\tilde\pi_\lambda,f)=\mathrm{trace}\big(M^{rat,\tilde G}_{\tilde M}(\pi_\lambda)
\mathrm{Ind}^{\tilde G}_{\tilde P}(\tilde\pi_\lambda,f)\big).
\]

In IX.5.4 MW put
\[
\rho(\pi_\lambda:\Lambda,\tilde P')=\rho_{P|P'}(\pi_\lambda)\rho_{P|P'}(\pi_{\lambda+\Lambda/2})^{-1}
\rho_{P'|P}(\pi_{\lambda+\Lambda/2})^{-1}\rho_{P'|P}(\pi_{\lambda+\Lambda})
\]
(display (2)). They note that the definitions give
\(M(\pi_\lambda;\Lambda,\tilde P')=\rho(\pi_\lambda:\Lambda,\tilde P')M^{rat}(\pi_\lambda;\Lambda,\tilde P')\),
and that \((\rho(\pi_\lambda:\Lambda,\tilde P'))_{\tilde P'}\) is a \((\tilde G,\tilde M)\)-family.

The identity follows from \(R^{rat}=\rho^{-1}J\) and from
\(\mu^{rat}_{P'|P}=\rho_{P|P'}\rho_{P'|P}\,\mu_{P'|P}\), which in turn follows from
\(r^{rat}=\rho^{-1}r\).

## The module

The \((\tilde G,\tilde M)\)-families are those of `Langlands.GMFamily`. A Euclidean space `E` with a
finite root set `R` and a Levi space `a` stand for \(\mathcal A_{\tilde M_0}\), the roots, and
\(\mathcal A_{\tilde M}\). The chambers `parabolics R a` stand for \(\mathcal P(\tilde M)\), each recorded
by its set of positive roots `P' : Finset E`. A family is a function
`Finset E → StrongDual ℝ a → ℂ`. As in `Langlands.GMFamily`, a point of \(i\mathcal A^*_{\tilde M}\) is
written \(i\Lambda\) with `Λ : StrongDual ℝ a`, so MW's parameter \(\Lambda\) corresponds to \(i\Lambda\) below.
`IsFamily R a c` is the \((\tilde G,\tilde M)\)-family condition: each \(c_{P'}\) is smooth, and adjacent
chambers agree on the wall. The value at \(\Lambda=0\) of a family is
`Langlands.TraceFormula.Ordinary.OutsideSplitting.coefficient R a c`. This is the limit
(`limUnder`) of \(c_{\tilde M}(i\Lambda)=\sum_{P'}c_{P'}(i\Lambda)\theta_{P'}(i\Lambda)^{-1}\) as
\(\Lambda\to0\) off the walls. The statements below do not assume `IsRootSet R` or
`IsLeviSpace R a`: they hold for every finite set `R` and subspace `a`.

An `IntertwiningFamily a V A` consists of:

* `imag : StrongDual ℝ a →ₗ[ℝ] V`, the inclusion \(\Lambda\mapsto i\Lambda\) of \(i\mathcal A^*_{\tilde M}\) into a
  complex vector space `V` standing for \(\mathcal A^*_{\tilde M,\mathbb C}\);
* `forward P'`, a `NormalizationData V` recording the roots of \(\Sigma_{P'|P}\) with their factors
  (so that `(forward P').factor`, `.rho` and `.rationalFactor` are \(r_{P'|P}\), \(\rho_{P'|P}\) and
  \(r^{rat}_{P'|P}\)), and `backward P'`, the same for \(\Sigma_{P|P'}\);
* `J P' λ`, the operator \(J_{P'|P}(\pi_\lambda)\), as an element of a complex algebra `A`. MW realize the
  induced spaces as spaces of functions on \(K\) independent of \(\lambda\) (IX.5.1), and `A` stands for
  the operators on this space.

Operator inverses are Mathlib's `Ring.inverse`, which inverts units and sends non-units to `0`.
Scalar inverses send `0` to `0`. The definitions are:

* `mu P' λ` \(=\mu_{P'|P}(\pi_\lambda)\) and `muRat P' λ` \(=\mu^{rat}_{P'|P}(\pi_\lambda)\);
* `ratJ P' λ` \(=R^{rat}_{P'|P}(\pi_\lambda)\), that is, `(forward P').partialNormalization (J P') λ`;
* `operator P' λ Λ` \(=M(\pi_\lambda;i\Lambda,\tilde P')\) and `ratOperator P' λ Λ`
  \(=M^{rat}(\pi_\lambda;i\Lambda,\tilde P')\), by the displayed formulas, with \(\lambda+i\Lambda/2\) written
  `λ + (2⁻¹ : ℂ) • imag Λ`;
* `rhoFamily P' λ Λ` \(=\rho(\pi_\lambda:i\Lambda,\tilde P')\);
* `RhoNonvanishing P' λ Λ`: the five values \(\rho_{P|P'}(\pi_\lambda)\), \(\rho_{P|P'}(\pi_{\lambda+i\Lambda/2})\),
  \(\rho_{P'|P}(\pi_\lambda)\), \(\rho_{P'|P}(\pi_{\lambda+i\Lambda/2})\), \(\rho_{P'|P}(\pi_{\lambda+i\Lambda})\) are
  nonzero. With Mathlib's values, \(\Gamma_0(s)\) and its inverse are `0` exactly when \(s\) is a
  nonpositive integer (a pole of \(\Gamma_{\mathbb R}(s)\) or of \(\Gamma_{\mathbb R}(s+1)\)). So the condition says
  that no real-root value at these points is a nonpositive integer. The module does not prove this
  equivalence.
* For a linear functional `tr : A →ₗ[ℂ] ℂ` (the trace) and `I : A` (standing for
  \(\mathrm{Ind}^{\tilde G}_{\tilde P}(\tilde\pi_\lambda,f)\)), `traceFamily tr I λ` is the scalar family
  \(\tilde P'\mapsto(\Lambda\mapsto\mathrm{trace}(M(\pi_\lambda;i\Lambda,\tilde P')I))\). `ratTraceFamily tr I λ` is the
  same with \(M^{rat}\).
* `weightedCharacter R tr I λ` \(=J^{\tilde G}_{\tilde M}(\tilde\pi_\lambda,f)\) and
  `rationalWeightedCharacter R tr I λ` \(=J^{rat,\tilde G}_{\tilde M}(\tilde\pi_\lambda,f)\) are the values
  `coefficient R a` of these two scalar families.

MW first form the operator \(M^{\tilde G}_{\tilde M}(\pi_\lambda)\) from the operator family and then take
the trace against \(\mathrm{Ind}^{\tilde G}_{\tilde P}(\tilde\pi_\lambda,f)\). The module instead applies the
linear functional \(\mathrm{trace}(\cdot\,I)\) to each member of the family and then takes the value at
\(\Lambda=0\) of the resulting scalar family. Both orders give the same number whenever this
functional is continuous for a topology in which the operator family has its value as the same
limit. The module does not formalize operator-valued families or that continuity. The twist by
\(\omega\) and the space \(\tilde G\) enter only through `I` and through the choice of `a`.

`RationalWeightedCharacterStatement` is the conjunction of three statements:

1. If `RhoNonvanishing P' λ Λ`, then
   `operator P' λ Λ = rhoFamily P' λ Λ • ratOperator P' λ Λ`, that is,
   \(M(\pi_\lambda;i\Lambda,\tilde P')=\rho(\pi_\lambda:i\Lambda,\tilde P')M^{rat}(\pi_\lambda;i\Lambda,\tilde P')\), the
   identity of IX.5.4. This is an identity between the totalized values. It needs no hypothesis on
   `J` or on the factors \(r\): where \(J_{P'|P}(\pi_\lambda)\) is not invertible both sides are `0`. At
   points where every operator inverse exists and every scalar involved is finite and nonzero, it
   is MW's identity.
2. If for each \(\tilde P'\in\mathcal P(\tilde M)\) the condition `RhoNonvanishing P' λ Λ` holds for all
   \(\Lambda\) near \(0\) off the walls (eventually along the filter `approach R a`), then
   `weightedCharacter R tr I λ` equals the value at \(0\), `coefficient R a`, of the product family
   `familyMul a (rhoFamily · λ) (ratTraceFamily tr I λ)`. This is an equality of the values defined
   by `limUnder`. It does not assert that the limits exist. In IX.5.4 MW combine this
   factorization with Arthur's product formula for \((\tilde G,\tilde M)\)-families; that step is not in
   this file.
3. If `RhoNonvanishing P' λ Λ` holds for all \(\Lambda\) and all \(\tilde P'\in\mathcal P(\tilde M)\), and both
   `traceFamily tr I λ` and the family \(\Lambda\mapsto\rho(\pi_\lambda:i\Lambda,\tilde P')\) satisfy `IsFamily R a`,
   then `ratTraceFamily tr I λ` satisfies `IsFamily R a`. This derives MW's assertion that
   \(M^{rat}\) is a \((\tilde G,\tilde M)\)-family, at the level of trace families, from Arthur's family
   property of \(M\) and the family property of \(\rho(\pi_\lambda:\Lambda,\tilde P')\) asserted in IX.5.4. On
   \(\mathcal P(\tilde M)\) the rational trace family is the trace family of \(M\) times
   \(\rho(\pi_\lambda:i\Lambda,\tilde P')^{-1}\).

## Scope

The file does not construct the representations \(\tilde\pi_\lambda\), the operators \(J_{P'|P}(\pi_\lambda)\)
or \(\mathrm{Ind}^{\tilde G}_{\tilde P}(\tilde\pi_\lambda,f)\), or the trace. These are the data `J`, `I` and
`tr`. The file does not prove that \(M\), \(M^{rat}\) or \(\rho(\pi_\lambda:\Lambda,\tilde P')\) are
\((\tilde G,\tilde M)\)-families, and statement 3 takes two of these properties as hypotheses. It does
not treat:

* the rationality of \(M^{rat,\tilde G}_{\tilde M}(\pi_\lambda)\) in \(\lambda\) or its polar hyperplanes;
* its regularity on \(i\mathcal A^*_{\tilde M}\) (IX.5.2 (1));
* properties (2)–(5) of \(J^{rat,\tilde G}_{\tilde M}(\tilde\pi_\lambda,f)\) (finitely many polar hyperplanes
  \(\langle\lambda,\check\alpha\rangle=c\), rapid decay in vertical strips, uniformity in the \(K\)-types);
* the Fourier transform \(J^{rat,\tilde G}_{\tilde M}(\tilde\pi,X,f)\), its extension to
  \(C^\infty_{ac}(\tilde G(\mathbb R))\), or the extension by linearity to
  \(D_{temp}(\tilde M(\mathbb R),\omega)\);
* Arthur's product formula and the expansion
  \(J^{\tilde G}_{\tilde M}=\sum_{\tilde L}\rho^{\tilde L}_{\tilde M}J^{rat,\tilde G}_{\tilde L}\) of IX.5.4 (3).

The file states the three statements above and does not prove them.

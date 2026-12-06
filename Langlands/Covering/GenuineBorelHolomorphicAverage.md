# Borel constant terms of holomorphic families of continuous functions

This module shows that the Borel constant term at a fixed point preserves
holomorphy of families of continuous functions on a group \(E\) mapping to the
adelic general linear group, such as a central cover, and draws the resulting
limit statement. Holomorphy of a
family with values in a topological vector space is the weak notion
`Langlands.Analysis.Meromorphic.IsHolomorphicOn` of Bernstein–Lapid §3.1: every
continuous linear form composed with the family is complex differentiable. The
space of values is \(C(E,\mathbb C)\), the continuous complex functions on the
cover \(E\), with the compact-open topology, that is, the topology of uniform
convergence on compact sets.

## Setting

Let \(K\) be a number field with compact additive adelic quotient
\(\mathbb A_K/K\). The group \(E\) carries a topology with continuous
multiplication, and comes with homomorphisms
\(p : E\to\mathrm{GL}_r(\mathbb A_K)\) and \(s : \mathrm{GL}_r(K)\to E\), which
enter through the unipotent lift family \(U\) defining the Borel constant term. Take an additive Haar measure \(\mu\) on
\(\mathbb A_K\) for which a fundamental domain of the principal adeles has
measure one (`IsCovolumeOneAdeleHaar`). Fix a continuous homomorphism \(l\)
from the adelic upper unitriangular group to \(E\).

## The average as a continuous linear form

`borelDomainAverage μ hμ l hc g` is the map
\[
  \varphi \longmapsto \int_{D} \varphi\bigl(l(x)\,g\bigr)\,dx
\]
on \(C(E,\mathbb C)\), where \(D\) is the fundamental domain
`patternAdeleDomain` of the full upper unitriangular pattern and \(dx\) is the
entry measure `patternAdeleMeasure` built from \(\mu\), restricted to \(D\). It
is a continuous complex-linear form for the compact-open topology.

The private lemma `integrable_orbit` gives integrability: \(D\) lies in a
compact set \(C\) (`patternAdeleDomain_subset_compact`), the integrand is
continuous, hence bounded on \(C\), and the restricted measure is finite
because \(D\) has measure one (`patternAdeleMeasure_domain`). Linearity is
`integral_add` and `integral_smul`. For continuity at \(\varphi\), the image
of \(C\) under \(x\mapsto l(x)g\) is compact, so functions \(\psi\) near
\(\varphi\) in the compact-open topology satisfy
\(|\psi - \varphi| < \varepsilon/2\) on it
(`ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn`). Since the
restricted measure is a probability measure, `norm_integral_le_of_norm_le_const`
bounds the difference of the integrals by \(\varepsilon/2 < \varepsilon\).

`borelConstantTerm_eq_borelDomainAverage` identifies this form with the Borel
constant term: if \(l\) is a compatible Borel lift for the unipotent lift family
\(U\) (`IsCompatibleBorelLift`), agrees with \(s\) on the rational upper
unitriangular matrices, and \(\varphi\) is left invariant under their images,
then `borelConstantTerm U φ g` equals the average. This is
`borelConstantTerm_eq_patternIntegral` from `GenuineBorelAverageComparison`.

## Holomorphy and limits

`BorelConstantTermPreservesHolomorphy U l μ` states, under the hypotheses on
\(\mu\) and \(l\) above, the following. Let \(X\) be a complex normed space,
\(W\subseteq X\), and \(H : X \to C(E,\mathbb C)\) holomorphic on \(W\) in the
weak sense, with each \(H(\nu)\), \(\nu\in W\), left invariant under the lifted
rational upper unitriangular matrices. Then for every \(g\in E\) the scalar
function \(\nu \mapsto\) `borelConstantTerm U (H ν) g` is complex
differentiable on \(W\). The universe of \(X\) is a parameter of the statement.

`borelConstantTerm_preservesHolomorphy` proves it by applying the weak
holomorphy of \(H\) to the continuous linear form `borelDomainAverage` at
\(g\), converting manifold differentiability to differentiability
(`mdifferentiableOn_iff_differentiableOn`), and replacing the average by the
Borel constant term on \(W\) by `borelConstantTerm_eq_borelDomainAverage`.

`BorelConstantTermHolomorphicLimit U l μ` adds a point \(\nu_0\) with
\(W\) a neighbourhood of \(\nu_0\), a filter \(L\) on \(X\) finer than the
neighbourhood filter of \(\nu_0\), and functions \(F(\nu) : E\to\mathbb C\)
equal to \(H(\nu)\) eventually along \(L\). Its conclusion is that for every
\(g\) the Borel constant term of \(F(\nu)\) at \(g\) tends along \(L\) to the
Borel constant term of \(H(\nu_0)\) at \(g\).
`borelConstantTerm_holomorphicLimit` proves it from the previous result:
differentiability on a neighbourhood gives continuity at \(\nu_0\), which is
restricted to \(L\) and transferred to \(F\) along the eventual equality.

## Role

`tendsto_borelConstantTerm_of_tendstoLocallyUniformly` in `GenuineBorelLimit`
passes Borel constant terms to the limit along a locally uniformly convergent
family. Here locally uniform convergence is replaced by a weakly holomorphic
extension with values in \(C(E,\mathbb C)\) across the limit point. Such an
extension is the form in which an analytic continuation of Eisenstein series
with values in a space of continuous functions provides the limit; the
module itself assumes the extension and does not construct it.

# Complex analytic functions on smooth scheme points

Let \(R\) be a complex scheme that is smooth of pure relative dimension
\(n\) over \(\operatorname{Spec}\mathbb C\). Its complex points carry two
descriptions in the Library. The ring-test points `complexPoints R` carry
the classical topology; on them `IsComplexAnalyticAt` is defined, and
`complexHolomorphicSections R V` is the algebra of scalar holomorphic
sections on an analytic open \(V\), assembled into the sheaf
`complexHolomorphicSheaf R`. The identity-test points `RationalPoint ℂ R`
carry the \(n\)-dimensional complex analytic manifold structure
`smoothSchemePointCharts`. The equivalence `rationalPointEquiv ℂ R`
compares them, and `rationalSchemePointHomeomorph` shows that it is a
homeomorphism.

This module shows that the two notions of analytic function agree in the
direction needed to apply manifold results to holomorphic sections.

## Main results

- `contMDiffAt_of_isComplexAnalyticAt`: if \(f\) is complex analytic in
  the sense of `IsComplexAnalyticAt` at the image of an identity-test point
  \(p_0\), then \(p\mapsto f(\texttt{rationalPointEquiv}\,p)\) is analytic
  at \(p_0\) for the charts `smoothSchemePointCharts`.
- `openOverPoint`: for Zariski opens \(W\subseteq W'\) of \(R\), a complex
  point of the open subscheme \(W\) viewed as a point of `complexPoints R`
  lying in the classical open `complexZariskiOpen R W'`.
- `contMDiff_holomorphicSection`: for Zariski opens \(W\subseteq W'\), a
  scalar holomorphic section on `complexZariskiOpen R W'` restricts to an
  analytic function on the complex points of the open subscheme \(W\), for
  the charts `smoothSchemePointCharts` of \(W\), which is smooth of the same
  relative dimension by `smoothOfRelativeDimension_openOver`.

## Proofs

By definition, `IsComplexAnalyticAt f y` provides a Zariski open \(U\)
containing \(y\), finitely many regular functions \(a_1,\dots,a_m\) on
\(U\) and a function \(F\colon\mathbb C^m\to\mathbb C\) analytic at the
vector of their values at \(y\), such that near \(y\) the function \(f\)
is \(F\) applied to the local values `complexLocalValue R U aᵢ`. Each such
local value, pulled back along `rationalPointEquiv`, is the value function
`localValue` on identity-test points, and it is analytic at \(p_0\) by
`contMDiffAt_of_pointEval`, because \(p_0\) lies over \(U\), where the value
agrees with stalk evaluation. (The local value is extended by zero off the
complex points of \(U\), so it need not be analytic, or even continuous,
away from \(U\); only analyticity at \(p_0\) is used.) Hence the vector of
local values is analytic at \(p_0\) by `contMDiffAt_pi_module_iff`, and so
is its composition with \(F\), which is analytic at the vector of values.
Continuity of `rationalSchemePointHomeomorph` pulls the neighbourhood of
\(y\) on which \(f\) equals this composition back to a neighbourhood of
\(p_0\), so \(f\circ\texttt{rationalPointEquiv}\) is analytic at \(p_0\).

For holomorphic sections, the predicate of `complexHolomorphicLocal` gives
at the image \(\iota_W(q_0)\) of a point \(q_0\) of \(W\) under the open
immersion \(\iota_W\) (`openOverι`) a function \(g\) complex analytic
there and equal to the section near it; this function depends on
\(q_0\). The first result makes
\(p\mapsto g(\texttt{rationalPointEquiv}\,p)\) analytic at the point
\(\iota_W(q_0)\) for the charts of \(R\). Composing with the analytic
inclusion of identity-test points (`contMDiff_rationalSchemePointsMap`
applied to `openOverι`) gives a function analytic at \(q_0\). The
neighbourhood of agreement is transported back to \(q_0\) by the
continuous inclusion followed by `rationalSchemePointHomeomorph`, so the
section is analytic at \(q_0\). As \(q_0\) is arbitrary, it is analytic
on all points of \(W\).

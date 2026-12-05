# The radical integral of one Weyl summand of the weak term

This module proves equation (9) of Waldspurger VI.4.1(ii) for one Weyl summand,
in the generic setting of two parabolic presentations \(P\), \(P'\) of a common
Levi \(M\) in a compact open subgroup \(K\). The integrand `oppositeIntegrand`
and the opposite dual value are defined in
`RationalSemistandardWavePacketWeakIntertwiningInputs`.

## Two general lemmas

`Langlands.Plancherel.DynamicOppositeContinuedTests.weakIntegral_at_one`. Let \(P = M U\) be a semidirect decomposition
with \(U\) closed, and let \(U'\) be a closed subgroup with
\(U\cap U' = 1\). Suppose a vector-valued standard weak integral of an induced
vector \(f\) over the quotient \((U\cap U')\backslash U'\) has the value
\(J_f\), for a quotient measure compatible with a Haar measure on \(U'\) and a
mass-one Haar measure on \(U\cap U'\). Then \(y\mapsto f(y)\) is weakly
integrable on \(U'\), with weak integral \(J_f(1)\). The proof evaluates the
integrand of the standard integral at the identity, where it is \(f(y)\). It
then uses `integrable_trivialQuotient_iff` and `integral_trivialQuotient`: when
the intersection is trivial, integration over the quotient is integration over
\(U'\).

`integral_tensor_of_tmul`. Let \(L(x)\) be a family of linear functionals on
\(M\otimes N\) and \(R\) one linear functional. Suppose that for every pure
tensor \(a\otimes b\), \(x\mapsto L(x)(a\otimes b)\) is integrable with integral
\(R(a\otimes b)\). Then the same holds for every tensor. The proof is induction
on tensors, using additivity of the integral.

## One summand

`integral_oppositeIntegrand`. Let \(z\) and \(t_w\) be unramified parameters.
Assume that \(z t_w\) lies in `pairFullDomainRegion` for the standard integral
from the parabolic of \(P\) to that of \(P'\), and that the radicals \(U\) of
\(P\) and \(U'\) of \(P'\) meet trivially. Let \(\delta_\varepsilon\) be a
function on \(U'\) with \(\delta_\varepsilon(u) = t_w(m_P(p))\) whenever
\(u = pk\) with \(p\) in the parabolic of \(P\) and \(k\in K\). Then for every
\(w\) in the coefficient fiber at \(z\) and every \(m\in M\),
\[
u\longmapsto \delta_\varepsilon(u)\,\texttt{oppositeIntegrand}(z, w, m, u)
\]
is integrable on \(U'\) for `radicalHaar`, and its integral is
`oppositeCoefficient` with first parameter \(z t_w\).

Proof. By `integral_tensor_of_tmul` it suffices to treat a pure tensor
\(f\otimes f'\), where \(f\) is an induced vector at \(z\) and \(f'\) a vector of
the dual factor. Let \(X'\) be the opposite dual value of \(f'\) and
\(\ell = X'\circ A(m)\), so that both sides are values of \(\ell\). Let \(\varphi\)
be the restriction of \(f\) to \(K\), and \(\tilde f\) the vector of the
induction at \(z t_w\) with the same restriction \(\varphi\).

- `DynamicCommonLeviCompact.compactFamily_spec` gives the standard weak integral
  of \(\tilde f\) from \(P\) to \(P'\) at the point \(z t_w\) of the full
  domain. Its value is the compact-picture family `compactFamily`.
- `Langlands.Plancherel.DynamicOppositeContinuedTests.weakIntegral_at_one`, with
  `OppositeIntertwiningHermitianAdjunction.sourceIntersectionHaar_univ` and
  `pairQuotientMeasure_isCompatible`, turns this into a weak integral of
  \(u\mapsto\tilde f(u)\) over \(U'\) with value the identity value of that
  family. `SmoothWeakIntegral.hasIntegral_twist_iff` removes the twist from the
  representation, and the weak integral is then evaluated at \(\ell\).
- For \(u = pk\) in \(U'\), `unramifiedLeviInductionCompactEquiv_symm_mul`
  computes \(\tilde f(pk)\) and \(f(pk)\) from \(\varphi(k)\). Since the parameter
  transport is multiplicative, \(\tilde f(u) = \delta_\varepsilon(u)\,f(u)\). So
  the integrand \(\delta_\varepsilon(u)\,\ell(f(u))\) is \(\ell(\tilde f(u))\).
- On the right, the operator `compactOperatorAt` at \(z t_w\) is
  `compactFamily`, because \(z t_w\) lies in the full domain. So the right side
  is \(\ell\) applied to the value at the identity of the induced vector whose
  restriction to \(K\) is the image of \(\varphi\) under `compactFamily`. This is
  the value of the weak integral in the second step.

Source. J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003): VI.4.1(ii),
equation (9), printed p. 312.
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)

# The Weyl coefficient of the regularized weak integral

`commonLeviRegularizedWeakIntertwiningTerm` defines the density-free Weyl summand
\(\Phi_s(\omega,\varepsilon)\) in Waldspurger VI.4.1(ii), equation (9). Its inputs
include a compact lift of \(s\), a section of the actual unitary orbit, a point
\(\omega\) of that orbit, and \(m\) in the target Levi. The field and the inducing
carrier have independent universes.

Write \(P\) for the source parabolic, \(P'\) for the target, and \(\bar P'\) for
its opposite. V.3 (1) expresses the comparison into \(\bar P'\) as
\[
c_{\bar P'\mid P}(s,\omega)
=\gamma(G\mid M)^{-1}
\bigl(1\otimes J_{P'\mid\bar P'}(s\check\omega)\bigr)
{}^\circ c_{\bar P'\mid P}(s,\omega).
\]
Substituting this identity into (9) gives the coefficient at \(m\), after
evaluation at \((1,1)\), of
\[
\gamma(G\mid M)^{-1}
\bigl(J_{P'\mid\bar P'}(s\omega\otimes\delta_{\bar P'}^\varepsilon)
\otimes J_{P'\mid\bar P'}(s\check\omega)\bigr)
{}^\circ c_{\bar P'\mid P}(s,\omega)\psi_\omega .
\]

The definition uses a representative of \(\omega\) supplied by
`componentOrbitPoint_surjective`. The opposite index is the one defined by
negating the target cocharacter. Its Levi is the target Levi, so the same point
gives a compact lift for the opposite index. The presentation of that index in
`WeylSectionComparisonData` gives the opposite parabolic and radical by
`CocharacterPresentation.parabolic_eq` and `CocharacterPresentation.radical_eq`.
The value of `fiberComparison` is transported back through `targetFiberEquiv`
and split by the actual product induction equivalence `tensorEquiv`.

The first induced factor is restricted to the common compact picture before
applying the operator at the parameter multiplied by
\(\delta_{\bar P'}^\varepsilon\). The determinant formula for the Haar modulus
makes this an unramified character of the actual parameter group. The second
factor uses `dualInductionEquiv`, which preserves the underlying functional and
uses the inverse unitary parameter. Both operators use the actual quotient Haar
normalization of `DynamicCommonLeviCompact.compactFamily`. The definition uses
that integral on its full convergence domain. At other parameters it chooses
an actual rational continuation with nonzero denominator if one exists, and
uses the zero map otherwise.

The tensor of the two identity evaluations is paired by `coefficientTensorMap`
at the same point \(m\) in the conjugate Levi. On a pure tensor \(e\otimes\ell\)
the pairing is \(\ell((s\omega)(m)e)\), equivalently evaluation of
\((s\check\omega)(m^{-1})\ell\) at \(e\). `SourceConstants.gammaReal` for the
source presentation and common compact gives the scalar in the displayed
formula.

Source. J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), V.3 (1) and
VI.4.1(ii), printed pp. 311–312, especially equation (9).
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)

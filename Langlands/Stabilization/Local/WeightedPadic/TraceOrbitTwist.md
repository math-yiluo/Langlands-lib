# Translation of virtual tempered traces

`TraceOrbitReduction.shift e s` is the endomorphism of `traceSpan M e`
induced by multiplying compact smooth tests on the ambient group by
\[
  \chi_s(x)=\operatorname{phase}(e(H_M(x)),s).
\]
Here \(H_M\) is `Weighted.twistedHeight M.α` in the rational chart, with
height zero at the origin. The construction and its laws follow from the
definitions in `TraceOrbits` and `TwistedInduction`. They apply over any
nonarchimedean local field in those definitions.

## The action on generators

Write \(D_{\tau,t}\) for `τ.traceAt e t`.
`Spectral.imaginaryTrace_eq_heightMultiply` gives
\(D_{\tau,t}(f)=\tau.\mathrm{trace}(\chi_t f)\). In particular
`traceAt_zero` recovers the untwisted parameter value. By
`Spectral.phase_add`, the transpose of multiplication by \(\chi_s\)
carries \(D_{\tau,t}\) to \(D_{\tau,t+s}\). It therefore preserves the
span, and restricting it gives `shift_traceVector`. A second induction
on the span gives `shift_unique`, since agreement on these generators
implies equality on sums and scalar multiples.

## Comparison of induced actions

Fix a rational inducing chart \(Q\) for \(N\) in \(M\), an inducing
representation \(\tau\), and a pullback \(p^*\) dual to `projectLinear Q d e`.
Set \(\nu'=\nu+p^*s\). The height of the unipotent radical is zero,
and `Weighted.leviHeightLinear_point` gives the projected height on the
embedded Levi. Consequently
\[
  \chi_s(i(m)ux)=\operatorname{phase}(d(H_N(m)),p^*s)\chi_s(x).
\]
Multiplying a section at \(\nu\) by \(\chi_s\) therefore gives a section at
\(\nu'\), with the original positive modulus factor. The multiplier is
locally constant and multiplication by \(\chi_{-s}\) is inverse to it.
For the section identifications \(R\) in `Induces`, write
\(A=R_{\nu'}^{-1}\chi_s R_\nu\) on the space at zero. Right translation
gives an equivalence from \(\chi_s\otimes\rho_\nu\) to \(\rho_{\nu'}\).

Let \(B_\nu\) be the origin operator and \(z=j(1)\). Evaluate `Induces`
with both the ambient and Levi elements equal to the identity. Every
point is \(z\alpha(x)\) for some \(x\), by bijectivity of the right
orbit map. The value of \(R_\nu B_\nu f\) there is
\(\omega(x)r(1)\tau.A((R_\nu f)(x))\), independent of \(\nu\) except for
the section on the right. Since `Weighted.twistedHeight_auto` gives
\(\chi_s(z\alpha(x))=\chi_s(z)\chi_s(x)\), `action_equiv` obtains
\[
  A B_\nu A^{-1}=\chi_s(z) B_{\nu'}.
\]
This direction of the comparison puts the positive phase on the right.

For the distribution \(D_\nu\) of \((\rho_\nu,B_\nu)\),
`BaseChange.twistedDistribution_eq_of_equivalent` transports both operators.
`BaseChange.twistedDistribution_twist_eq_comp` moves the ordinary twist
onto the test, and linearity in the origin operator yields
\(D_\nu(\chi_s f)=\chi_s(z)D_{\nu'}(f)\). This argument only uses the
section equivalences and their two action formulas.

## The orbit monomial

`shift_induce` applies this identity to each term of `OrbitSource.formula`.
All terms share the factor \(\chi_s(z)\). By `InducedOrbit.dual` and
`OrbitSource.offset`,
\[
  \operatorname{phase}(y,\nu)\chi_s(z)=\operatorname{phase}(y,\nu+p^*s).
\]
Thus the shifted virtual trace is the orbit vector at \(\nu+p^*s\).
Together with uniqueness this proves the last two assertions in
`TraceOrbitsStatement` independently of the existence of a spanning
collection of orbits or the uniform image assertion.

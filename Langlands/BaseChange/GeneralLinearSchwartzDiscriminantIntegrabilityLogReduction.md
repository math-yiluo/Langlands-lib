# From orbital bounds with a logarithmic loss to discriminant-weighted integrability

`GeneralLinearSchwartzDiscriminantIntegrabilityLogReductionStatement` is the
implication
`GeneralLinearSchwartzOrbitalLogBoundStatement → GeneralLinearSchwartzDiscriminantIntegrabilityStatement`.
The theorem `generalLinearSchwartzDiscriminantIntegrability_of_orbitalLogBound`
proves it.

Let \(F\) be a nonarchimedean local field of characteristic zero, \(n>0\) and
\(G=\mathrm{GL}_n(F)\) with a Borel Haar measure, with \(\Xi\) the Harish-Chandra function of the
standard integral compact (`rationalXi`), \(\sigma\) the logarithmic matrix
height (`matrixHeight`) and \(D\) the Weyl discriminant. The hypothesis gives,
on every rational maximal torus \(T\), exponents \(r_T,C_T\ge0\) and
\(N_T\in\mathbb N\) with
\[
  |D(t)|^{1/2}\int_{T\backslash G}\Xi(x^{-1}tx)(1+\sigma(x^{-1}tx))^{-r_T}\,d\dot x
  \le C_T\,(1+|\log|D(t)||)^{N_T}
\]
for regular \(t\in T\) with \(0\le\operatorname{ord}_F(\det t)<n\). The
conclusion is that for some \(R\) the function
\(|D(g)|^{-1/2}\,\Xi(g)\,(1+\sigma(g))^{-R}\) is integrable on that
determinant window of \(G\).

This is the Weyl integration step from Corollary 2 to Corollary 3 to Theorem 2
of Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group* (1991), printed p. 106 (PDF p. 117). Clozel integrates
the normalized bound without the logarithmic factor; here the factor
\((1+|\log|D(t)||)^{N_T}\) is integrated over the torus by
`WeylTorus.integrableOn_log_weylDiscriminant_mul_rpow_neg`.

## Proof

The proof follows the one of
`generalLinearSchwartzDiscriminantIntegrability_of_orbitalBound` in
`GeneralLinearSchwartzDiscriminantIntegrabilityReduction`, and the two private
helper lemmas are the same. Evaluation of the identity matrix representation on
a rational point gives its matrix under the rational-point equivalence, and the
two entry norms take the maximum of the same residue-normalized absolute
values, so `rationalHeight` for the identity representation equals
`matrixHeight` after transport. This gives continuity of the height in the
matrix model. The standard integral compact is open, which gives positivity and
continuity of `rationalXi`.

Choose a finite set of torus representatives
(`WeylTorus.exists_representativeSet`) and compatible Haar and quotient
measures. For each representative \(T\), the hypothesis supplies \(r_T\),
\(C_T\) and \(N_T\). The theorem
`WeylTorus.integrableOn_log_weylDiscriminant_mul_rpow_neg`, applied with the
exponent \(N_T\), supplies \(d_T\in\mathbb N\) such that
\((1+|\log|D(t)||)^{N_T}(1+\sigma(t))^{-s}\) is integrable on the regular
points of \(T\) for every \(s>d_T\). Choose \(R=\sum_T(r_T+d_T+1)\), so that
\(s_T=R-r_T>d_T\) for every \(T\).

The torus height comparison `WeylTorus.exists_matrixHeight_le_conjugates`
supplies \(B_T\ge0\) with \(\sigma(t)\le B_T+\sigma(g)\) for every conjugate
\(g\) of \(t\), hence \(1+\sigma(t)\le(1+B_T)(1+\sigma(g))\). Splitting the
power at exponent \(R\) into the power at \(r_T\) and the extra power at
\(s_T\), and then applying the hypothesis, bounds the normalized orbital
integral at exponent \(R\) of a regular \(t\) in the window by
\[
  C_T\,(1+B_T)^{s_T}\,(1+|\log|D(t)||)^{N_T}\,(1+\sigma(t))^{-s_T}.
\]
The lower integral of this function over the regular parameters in the window
is at most its integral over all regular points of \(T\), which is finite by
the choice of \(d_T\).

The nonnegative ordinary Weyl formula with square-root discriminants
(`ordinaryWeylDiscriminantWindowLIntegral`) expresses the weighted lower
integral over the window of \(G\) as the finite sum of these torus integrals
with inverse Weyl group cardinalities. Measurability and nonnegativity of the
weight turn finiteness of its lower integral into integrability on the window.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in Barker and Sally (eds.), *Harmonic Analysis on
Reductive Groups*, Progr. Math. 101, Birkhäuser (1991), Corollaries 2 and 3 to
Theorem 2 and the first sentence of the proof, printed p. 106 (PDF p. 117).
Literature ID `provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`,
SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.

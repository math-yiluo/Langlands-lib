# Proper induction and cuspidality of the local map

`TwistedCuspidalStatement` formulates the last step of the geometric
construction in Mœglin–Waldspurger, vol. 2, VIII.4.4, p. 977. Work
over a nonarchimedean local field of characteristic zero. Fix the
measured pair, stable coordinates, local induction hypotheses and
expansions of [TwistedMeasuredDefect](TwistedMeasuredDefect.md).
Write \(f\) for a class in the domain of \(\epsilon_{\tilde M}\),
with the prescribed vanishing near the exceptional parameters.

Take a chain \(\tilde R\subset\tilde M\subset\tilde G\) with
\(\mathcal A_{\tilde M}<\mathcal A_{\tilde R}\).
`NormalizedTerm` specifies a map \(c\) on compact orbital classes
by the normalized parabolic integral on representatives, using
the source character and the measures of the Levi chart.
Induction of a distribution is the transpose \(c^*\). As in the
measured comparison, the ambient test and the distribution on the
Levi use the Haar line and its dual in their chosen coordinates.

`InducedRows` takes the following descent inputs from vol. 1,
II.1.7, fifth property and lemma, p. 199, II.1.14(i), pp. 233–234,
and II.1.15(1), p. 258.

* A finite family of factorizations through \(\tilde L\) has the
  same normalized constant terms and the same real coefficients
  \(d_{\tilde R}^{\tilde G}(\tilde M,\tilde L)\) on both sides.
  Assume ordinary descent on geometric distributions.
* For each Levi datum on \(\tilde R\) choose a datum on \(\tilde M\).
  Assume that induction preserves the allowed stable distributions,
  commutes with transfer and satisfies individual endoscopic descent.
  Each lower term uses the lower endoscopic integral on the transfer
  of the individual stable distribution, as on p. 258.
* When \(\mathcal A_{\tilde L}\ne\mathcal A_{\tilde G}\), the lower
  triplet precedes the ambient one and its comparison inputs belong
  to the given induction domain. The ambient family has the transfer
  kernel condition of `ComparisonInputs`.

For each geometric \(\tau\) on \(\tilde R\), the induced distribution
\(c^*\tau\) is geometric on \(\tilde M\). The ordinary and endoscopic
integrals agree there as functionals on the whole ambient compact
quotient. On the domain of the local map the finite sum of the component
functionals of \(c^*\tau\) therefore evaluates to zero on
\(\epsilon_{\tilde M}(f)\). The second conclusion is cuspidality in
compact components, for every height \(a\),
\[
 c\bigl(\operatorname{component}_a(\epsilon_{\tilde M}(f))\bigr)=0.
\]
The passage to a single component uses the affine height projection
of [LeviHeightStatement](Weighted/LeviHeightStatement.md). It needs
only the compact parabolic integral. The statement is conditional on
the specified descent data for the chosen proper Levi.

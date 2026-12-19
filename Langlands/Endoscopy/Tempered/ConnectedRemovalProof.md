# Comparing the generic coefficients

`Langlands.Endoscopy.Tempered.connectedRemoval` proves
`ConnectedRemovalStatement`. It applies `removalOfInputs`, which derives the
statement from `Whittaker.BruhatHeredityStatement`,
`GenericCoefficientStatement` and `Generic.RegularTestStatement`, to the
Library theorems `Whittaker.bruhatHeredity`, `genericCoefficient` and
`Generic.regularTest`. The argument is the coefficient comparison in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D, §D.4, pp. 188–189, for the operator and the
proportionality of §D.2, pp. 181–182.

## Whittaker spaces of the fixed inductions

`SmoothStrong` for the Levi family gives an index \(b\in J\) with a nonzero
Whittaker functional for \((U_M,\chi_M)\), unique among all indices with
this property. The Weyl fixation hypothesis places \(b\) in \(J^W\); call
this fixed class \(b_0\). For each fixed class, `bruhatHeredity` (applied
to the closedness, cocompactness, limit, open-kernel, `HeredityGeometry`
and smoothness hypotheses) gives a linear equivalence between the
\((U_M,\chi_M)\)-functionals on \(\rho_b\) and the \((U,\chi)\)-functionals
on the normalized induction \(I_b\). Transporting the Levi multiplicity-one
hypothesis across it gives
\(\dim\operatorname{Hom}_U(I_{b_0},\chi)=1\). At any other fixed class a
nonzero functional on the induction would give one on the Levi
representation, so uniqueness in `SmoothStrong` forces equality of the
underlying indices, hence of the fixed classes.

## The operator side

These are the hypotheses of `genericCoefficient` at \(b_0\), together with
`FixesGeneric`. It supplies coefficients \(c_a\) on the summand
occurrences \(a\) of the splittings, the trace expansion
\(A(f)=\sum_a c_a\,\Theta_a(f)\), the identity
\(\sum_{a\text{ generic}}c_a=1\), and a nonzero Schwartz–Bruhat \(f\) on
\(G\) with \(A(f)=1\).

## The regular test and the scalar

On a matching pair \((f,f')\), proportionality and the trace expansion give
\[
  B(f')=e\,A(f)=\sum_a (e\,c_a)\,\Theta_a(f),
\]
that is, the weighted character of `occurrenceFamily D` with weights
\(e\,c_a\). `regularTest` is applied with this source family and weights,
with the target family \(\sigma\) and weights \(t_a\), the given
`RegularTest` data, the identity values \(d_r(a,1)=t_a\), and
`SmoothStrong` at each target Whittaker datum. Its conclusion, in which
the source genericity indicator is the predicate `Generic D U χ`, reads
\[
  1=\sum_a \mathbf 1_{\{a\text{ generic}\}}\,e\,c_a
    = e\sum_{a\text{ generic}}c_a=e.
\]
Substituting \(e=1\) in proportionality proves \(B(f')=A(f)\) on every
matching pair. The nonzero test with \(A(f)=1\) is the one from the
operator side.

## Scope

The Bruhat geometry, the finite splittings of the inductions, the action
of the operator on the generic summands and the normalized regular test
data are hypotheses of the statement. The proof constructs none of them.

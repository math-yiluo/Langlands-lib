# Trace transfer along the Harris split centre

Let \(G\) be the Harris real group, \(A^+\) its positive scalar subgroup and
\(G_1=\{g:|\nu(g)|=1\}\) its norm-one section. The decomposition
`splitCentreContinuousEquiv` identifies \(A^+\times G_1\) with \(G\) by multiplication.
It uses the full section, including elements of negative multiplier whenever they exist.
For Haar measures \(\alpha\) on \(A^+\) and \(\mu\) on \(G_1\),
`splitCentreProductMeasure` pushes \(\alpha\otimes\mu\) forward under this map.
`isHaarMeasure_splitCentreProductMeasure` proves that this is a Haar measure on \(G\).

## Averaging the full-group function

For a continuous weight \(w\) on \(A^+\) and a smooth, compactly supported function \(f\)
on \(G\), `splitCentreAverage` is the function

\[
s(g)=\int_{A^+}w(r) f(rg)\,d\alpha(r),\qquad g\in G_1.
\]

The support is contained in the projection to \(G_1\) of the compact support of the pullback
of \(f\) to \(A^+\times G_1\). The projection to \(A^+\) of that same support is a compact
set \(L\) containing the support of every scalar fibre above \(G_1\).

For smoothness, the proof uses the integral over \(L\) to extend \(s\) locally in the
real algebra coordinates. In each coordinate system scalar multiplication is the continuous
family of linear maps \(y\mapsto r y\). Near a fixed point of \(G\), compactness allows the
proof to use finitely many local smooth models of \(f\) for the products by \(r\in L\).
A partition of unity in the scalar variable splits the integral among those models.
Each term is smooth by `Langlands.Analysis.compactLinearParameterIntegral`, applied on the
intersection of \(L\) with the support of its partition function.

The left translates by `harrisCompactFactor` of a full-group function with finite compact
translation span generate a finite-dimensional space. The proof checks integrability on each
scalar fibre for every element of that space by linearity from the translates of \(f\).
Averaging defines a linear map on this space. Positive scalars commute with the compact
factor, so each section translate belongs to the range of this map.

## Equality of the integrated actions

For a representation with central character \(\chi^{-1}\), take
\(w(r)=\chi^{-1}(\operatorname{scalarCentral}(r))\). A matrix coefficient of any such
representation against a nonzero vector recovers \(w\) and proves its continuity.
For each Hilbert vector the full-group orbit integrand is continuous and compactly supported
on the product. Fubini's theorem and the scalar action show that the full-group integral
against `splitCentreProductMeasure` equals the \(G_1\) integral of the averaged function
against \(\mu\). This allows the same trace-class operator witness in
`RealRepresentation.HasTrace` on the section and in the full-group integral.
`harrisSplitCentreTraceTransfer` assembles these properties for a single section function
valid for all representations with the indicated inverse central character.

## Reduction of trace isolation

`HarrisFullGroupTraceRealizationStatement` assumes a smooth, compactly supported full-group
function with the prescribed trace profile on the Harris tempered representations at
\(\chi^{-1}\). Its profile conditions are the same as those of
`HarrisFixedCentralTraceRealizationStatement`. It reuses the given proper induced families
and requires their profile sums to vanish at each imaginary relative parameter.
The result `harrisFullGroupTraceIsolationReduction` takes this full-group realization and
`HarrisProperInductionDisjointnessStatement` on a common family system. The averaging proof
provides relative realization. When the character admits no representation, the zero
section function suffices for that realization. The result then applies
`harrisDiscreteSeriesTraceIsolationReduction` to obtain the exact
`HarrisDiscreteSeriesTraceIsolationStatement`.

The full-group premise is an internal specialization motivated by the trace formulation
of invariant Paley–Wiener on the full real tempered dual. Its derivation from that theorem
requires comparing the relative Harris spectrum and proper families with the full-group
cuspidal induction data, and accounting for twists by the split central character.
The disjointness premise corresponds to the use of Langlands' disjointness theorem in the
compact-centre corollary. Both are hypotheses of this reduction.
[Clozel–Delorme (1990), §2.1, p. 198, §5.1, Theorem 1′, pp. 211–212, and §5.2, pp. 212–213](https://www.numdam.org/articles/10.24033/asens.1602/).

# Removing the coarse exponent from complex character data

The zero outer exponent condition in `complex_matches_torus` can be
achieved by changing the coarse parameter. This module computes that
change and shows that it preserves the data used on the fine side.

## The change of characters

Let \(Z\) be a coarse pinned path with source pair \(P\) and standard
source Levi \(C\). For complex character data \(d\), put
\(\nu=\mathrm{torusExponent}(P,d)\) and let \(s\) be the shift of \(Z\)
for \(\nu\) and complex degree two. For the coordinate axis \(e_i\),
write \(s_i=s(\mathrm{restrict}_C(e_i))\). `Z.centeredData d` keeps the
circle weight of \(d_i\) and subtracts \(s_i\) from its exponent, using
`characterOfParams`. The resulting characters \(\chi'_i\) satisfy

\[
  \chi_i(z)=\chi'_i(z)\,|z|_{\mathbb C}^{s_i},
  \qquad |z|_{\mathbb C}=z\bar z .
\]

This is `centeredData_recover`, by the additivity of complex powers in
the exponent for a nonzero base. On the unit circle the characters
agree. Evaluating their standard representations there proves equality
of the angular parameters on any Levi (`centeredData_angular`).

## Inner and outer forms

Suppose the refinement by an inner pair \(A\) has split matrices for a
Levi \(L\) with full split centre. Write a fine coordinate axis in the
refinement as \((X,Y)\) in the inner and outer split parts. By
`Spans.shift_outer` for the coarse pinned path, \(2s_i=\nu(Y)\).
The original doubled exponent on the axis equals the inner form on
\(X\) plus \(\nu(Y)\). Subtraction gives `centeredData_axis`.

Assume also that the fine split matrices span the refined split part
over the reals. `Spans.ext_axes` shows that equality on these axes
determines a real linear form on the split part with complex values. The proof expands each integral
cocharacter in axes, applies `shift_eval` with degree one and uses
real spanning. Consequently the new form on the refinement is the old
inner form combined with zero outer form. Evaluating on each summand
gives the two equalities in `centeredData_forms`.

For unitary input data the original fine form is purely imaginary on
the integral cocharacters by the coordinate formula, hence on their
real span. Evaluating on \((X,0)\) shows that each new exponent is
purely imaginary. This gives `centeredData_unitary`.

## Matching with the centered coarse parameter

`PinnedPath.complex_matches_centered` assumes unitary data, compatible
coarse and refined pinned paths and simultaneous weight and folded
paths with the same first signed Weyl element. The source Levis are
standard with split action, the fine source has full split centre and
satisfies `RootModel.EvenEntries`. The first coarse crossing set is
\(\{\delta\}\). Both first lifts have the same representative, whose
inverse adjoint action takes the target inner regular element to the
source inner regular element. The pinned root model gives fine spanning.

Applying `complex_matches_torus` to the centered data and substituting
the two unchanged quantities gives `MatchesPositions` with the original
angular fine parameter and original inner form. The coarse axis and
block at \(\delta\) come from the centered coarse parameter. The common
additive character scale is a complex unit and the common volume is
positive. Both spectra are standardized to scale and volume one while
retaining axes, grades and Weil blocks. The recovery formula is a
character identity and does not identify the two unshifted coarse spectra.

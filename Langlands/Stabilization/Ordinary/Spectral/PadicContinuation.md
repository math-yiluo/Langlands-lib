# Matching shifted p-adic coefficients by continuation

This is a conditional step for the inversion of spectral forms in
Arthur, *A stable trace formula I*, §6, pp. 84–85 and 88. It combines
the continuation argument of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.4.5(i), pp. 1195–1196, with the
height coefficients of X.4.2, pp. 1183–1184. Chamber averaging uses the
convention of Arthur, *Intertwining operators and residues I. Weighted
characters*, §7, p. 50, as implemented in `WeightedFourier.shifted`.
The argument here concerns the leading terms of the invariant recursion.

## From real arguments to a shifted axis

For one local datum \(t\), `Rows.Line` specifies meromorphic source
terms \(F_a\) on the character block and meromorphic scalar terms
\(G_l\) on a second Levi interval. On the real axis of the complex
parameter, corresponding to unitary twists, the source vector is required
to be `atHeight` of an inducing class. The sum of the scalar terms must
be `stableHeight` of the same class and height. These can vary with the
real argument. By `Rows.transform_height`,
\[
 \sum_a \Delta_{ta} F_a(s)=\sum_l G_l(s) \qquad (s\in\mathbb R).
\]
The coefficients of the unweighted row stay fixed. Applying
`meromorphic_eq_of_real` to the two meromorphic sums gives equality in
every punctured neighborhood and equality of values wherever both sums
are continuous.

`meromorphic_contour_on` also handles exceptional values along an
arbitrary parameterized contour. The discrepancy set is closed and
discrete in the complex plane, hence countable by the Lindelöf property.
If both sums are continuous at any argument whose fibre in a specified
part of the parameter space has nonzero measure, every discrepancy fibre
in that part is null. Their countable union is null. `Line.ae_eq` applies
this reasoning on each of countably many lines separately. The fibre
condition matters for contours with atoms.

## Height coefficients and matching

`Contour` allows the line and its evaluation point to vary with the
chamber and imaginary parameter. `of_regular` uses almost everywhere
continuity of both sums. `of_fibres` uses countable range of the line
in each chamber and the preceding fibre condition. Both give almost
everywhere equality of the sums in each chamber.

For `shifted_eq`, multiply by the inverse central height phase and
integrate, retaining the real exponential and chamber weights. Separate
integrability of each phased term permits moving each finite sum through
the integral. `change_of_shifts` applies the resulting identity to two
specified shifted expansions of the leading rows. Determination by
regular target evaluations then gives the inducing-test match of
`PadicBlock.Change` for the given commuting matrices. No existence of
meromorphic families, regular shifts, integrability or identification of
an actual weighted character with these expansions is asserted here.

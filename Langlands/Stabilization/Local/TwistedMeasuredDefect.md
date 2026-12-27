# The compact correction to the local map from measured rows

This is a conditional form of the calculation in Mœglin–Waldspurger,
vol. 2, VIII.4.1–4.4, pp. 970–978. Work over a nonarchimedean local
field of characteristic zero, in the chosen Haar coordinates. Write
\(I^{\mathcal E}-I\) for the defect of the invariant weighted integral.
The compact terms have opposite order to the theta terms in the identity

\[
 (I^{\mathcal E}-I)(\gamma,f)
  = ({}^c I^{\mathcal E}-{}^c I)(\gamma,f)
    + I^{\tilde M}(\gamma,({}^c\theta-{}^c\theta^{\mathcal E})f).
\]

`MeasuredPair` gives the common coordinates for the two constructions.
On the ordinary side it uses the modified weighted point integrals,
the compatibility with the relations of II.1.5 in `PointMeasures.Presentation`,
the conjugation and height laws, and the maps `OrdinaryMaps` of the
invariant recursion. The top and bottom identifications are required
for every solution of that recursion. `TwistedInvariant` gives existence
and uniqueness. On the endoscopic side `MeasuredLink` uses stable
subtraction at the prescribed auxiliary targets and the principal and
transferred cases of the single-datum link. The label locus must include
the common regular parameters. For each datum the link is required on
stable distributions carried by the inverse image of some **finite**
set of labels in that locus, as specified by `TransferLabels.CarriesOne`.
The finite set may depend on the distribution. This distinction matters
when the locus has boundary points. Testing local constancy on the
whole locus could include distributions supported on its boundary.
`TwistedMeasuredDescent` identifies the resulting compact form with the
measured transfer sum on these inputs.

The proper comparison hypotheses are equality of the invariant forms
at levels below the top on common regular masses and equality of the
compact theta maps above the bottom. The diagonal and the identifications
at both ends fix the normalization. The hypotheses include the input
to stable comparison in `TwistedStableComparison`, in particular its
explicit cuspidal separation assumption. The result does not establish
these induction, spectral or comparison inputs.

`TwistedMeasuredDefectStatement` gives the displayed identity on common
regular masses. For each test the first term vanishes outside a compact
set of Levi labels. Assume in addition the two local induction hypotheses
for weighted comparison and germ pairs, and the compatible expansions
of `TwistedPatching` at every Levi parameter. On the subspace of tests
vanishing near the exceptional classes the constructed `epsilon` realizes
the defect, with `MeasuredPair.difference` as the theta term. A linear
map to compact orbital classes gives the correction. Its evaluation on
each common regular mass is exactly `MeasuredPair.correction`. Finally
the sum of the height components against any geometric distribution
has finite support and evaluates to the invariant defect. The assertion
about singular distributions uses the germ expansions. The compact
endoscopic link itself is only used on the specified locus.

# Reduction to a single integrable orbital measure

`hasChartOrbitalDisintegration_of_integrable` gives a criterion for the
orbital disintegration of a multiplier chart. It is derived for the products
with multiplier conditions of Kottwitz (1986), §4, pp. 249–250 and Clozel
(1990), §6.1, pp. 282–285. The argument combines the chart fibration and
class sum formulas with quotient measure scaling.

`HasIntegrableOrbitalMeasure` requires a single pair of two-sided Haar
measures on the group and the twisted centralizer, together with a compatible
quotient measure integrating every Schwartz–Bruhat orbit function absolutely.
The lemma `forall_haar` writes arbitrary Haar measures as positive scalar
multiples of the given ones. Right invariance is preserved, and
`IsCompatible.smul_eq_smul` shows that integrability transfers to every
compatible quotient measure.

Write $q$ for the multiplier projection, $K$ for the level and $T$ for the
centralizer. Suppose the class indexing is valid and every eligible level
multiplier lies in the denominator of the index. Then $q(T)\cap q(K)$ is
the image of precisely the elements of $K$ whose twisted conjugates lie in
the chart. Indeed the condition on multipliers gives the inclusion in
$q(T)$, and equality of scalar projections with a centralizer element forces
eligibility. This subset of $K$ is closed by continuity and closedness of the
chart. Its image is compact, hence closed in the Hausdorff scalar quotient.
As $q(K)$ is open, `isClosed_chartCentralizerImage` gives closedness of $q(T)$.

The criterion uses a compact open level with open multiplier image and a
continuous multiplier into a Hausdorff abelian group. The multiplier range
has a compact open neighborhood of one. The open mapping theorem now makes
the surjection to the range an open quotient map. It transfers second
countability and detects closedness of the scalar constraint in the range
by closedness of the chart. Thus the scalar quotient has the required
separation, countability and local compactness properties. The normalized
fibration and its class sum apply under level stability and the stated
support hypothesis for spherical extensions.

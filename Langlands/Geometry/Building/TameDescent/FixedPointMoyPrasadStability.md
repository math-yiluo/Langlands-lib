# Stability of Moy–Prasad groups in fixed-point descent

`MaximalUnramified.FixedPointMoyPrasadStabilityStatement` uses the
fixed-point embedding, torus inclusion, and stable ambient split torus
of Kaletha and Prasad, Proposition 12.8.5, printed pp. 462–463
(PDF pp. 493–494). For every depth function on the lower character
lattice and every point of the lower apartment, the conjugated
ambient group formed with the pulled-back depth function is stable.
The proof applies to any group of automorphisms with the supplied
fixed-point and chart properties. The depth function may take
ordinary, strict, and infinite values as in the corrected §1.6 of
the authors' corrections of 1 November 2024, PDF pp. 21–22.

The theorem `isChartIso_eq_buildingComparison` identifies a supplied
chart isomorphism along a based group isomorphism with the comparison
that transports the actual torus and root datum. Both maps are
equivariant on the whole building by the translated chart formulas.
Apply the inverse of the canonical comparison to the image of a
vertex under the supplied isomorphism. The result is fixed by the
vertex one-stabilizer, whose fixed locus is that single vertex.
This proves equality on vertices. On the source apartment equality
extends along closed segments, using the affine chart formulas
and the independence of interpolation between charts. Each point
lies in the convex hull of the vertices of its facet closure.
Equivariance then proves equality on every translated apartment.

For \(t\in\Theta\), conjugating \(\theta(t)\) through the chart
translation gives a group automorphism acting on the ambient split
torus by \(u(t)\). Cancellation against the torus inclusion gives
the inverse \(u(t^{-1})\) and shows \(u(t)\circ f_0=f_0\), since the
image of \(c\) is fixed. Character transport therefore preserves the
pulled-back depth function. The supplied building action, conjugated
through the same chart translation, fixes the image apartment point.
By `isChartIso_eq_buildingComparison`, so does the canonical building
comparison. Injectivity of the apartment map gives equality of the
apartment points used for the filtration. Applying
`map_depthMoyPrasad_comparison` and undoing the conjugation proves
stability of the original ambient subgroup.

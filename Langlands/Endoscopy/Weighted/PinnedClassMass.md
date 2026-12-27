# One covering index ratio per twist

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146 and §5.3, p. 151, compares the measures in passage to the
covering group. The result here concerns the **index ratio** underlying
that comparison. Its interpretation as a compact volume uses the
original mass-one and covering product normalizations of
`ClassChart.NormalizedAt.class_mass`.

Fix one exponential position with transfer data. Write \(q\) for the
projection of the rational centralizer by the image of its rational
cover, \(K\) for the original unit subgroup, and \(U_x\) for the
largest compact subgroup of the stabilizer of representative \(x\).
`classRatio` is the ratio

\[
 \frac{[qK:qK\cap qU_x]}{[qU_x:qK\cap qU_x]} .
\]

`twistRatio` takes the representative covering the shifted base point.
Its independence of this choice follows from `Transfer.classRatio_eq`.

The Levi is a torus centralizer, so its inclusion, composed with the
lower group isomorphism, embeds rational points topologically. The
chart's Levi coordinates identify the inverse image of the ambient
stabilizer with the shifted one, put the entire ambient stabilizer in
the Levi, and identify the inverse image of the covering image with
the image of the covering Levi. Thus the restriction of \(q\) kills
the latter. Applying `ShiftedClass.projected_equiv` with the orbit
factor of the pinned chart, then `ProjectedEquiv.ambient` and
`compact_eq`, proves \(qU_x=qU_{x'}\). The two index ratios agree by
`ClassChart.classMass_congr`. Finally `Transfer.combined_mass` uses
`ClassChart.unitMass_eq` to remove the refined transporter at every
label in the combined presentation.

This argument compares representatives within one twist. The ratio
can still depend on the twist.

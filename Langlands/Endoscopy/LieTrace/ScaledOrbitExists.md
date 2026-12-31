# Small dilations and the group orbital integral

Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), I.5–6, p. 45 and the remark of III.1, pp. 48–49,
uses dilation and the exponential to pass from a Lie algebra orbital
integral to a group integral. `ScaledOrbitExistsStatement` isolates the
existence of the group data required for this passage in
`EquisingularOrbitalStatement`.

Let \(X\) be the ambient image of a Levi Lie algebra element \(Y\). Work in
characteristic zero with untwisted Arthur heights and a Levi chart whose
origin is the identity. Assume rational Jordan data exist for every Levi
group point, and that the full rational stabilizer \(Z\) of \(X\) lies in
the Levi. Fix a Haar measure on the ambient rational group and an
`OrbitMeasure` for \(Z\). For every `IsTraceChart` exponential \(e\), there
is a neighborhood of zero in the base field such that every nonzero \(s\)
in it admits `ScaledOrbit` data. In particular there are such scales in
every neighborhood of zero.

These data include a Levi point mapping to \(e(sX)\), its Jordan data and a
smooth model of the ambient group centralizer whose identity component
maps into the Levi. The image \(H\) of the rational points of this component
lies in \(Z\). The measure for \(H\) must give counting measure on the finite
quotient \(H\backslash Z\) relative to the prescribed measure on \(Z\).
This is the normalization needed to compare the two quotient integrals
when the centralizer is disconnected. Neither regularity nor semisimplicity
of \(Y\) is required.

# Full fixer for compact reduction

`Compact.Full` requires that the source of compact reduction consist
of precisely the rational points of height zero preserving every
geometric Lie bound of the chart (`Chart.Fixes`). This uses the full
fixer convention of Waldspurger, *Changement de caractéristique pour
les intégrales orbitales pondérées*, §3.3. It imposes a condition on an
existing reduction and makes no assertion of existence or connectedness.

`Chart.Coordinates.splitBound_iff` proves that testing the geometric
bound at a rational Lie vector extended to the separable closure is
equivalent to testing membership in the rational Lie lattice. The
coordinate specification identifies the extended coefficients. The
valuation comparison in `TameGrading` carries each rational bound to
the corresponding real one, including the value at zero, and
`ratToRealTop_le_iff` reflects the inequality. These are the toral and
root bounds of Waldspurger, *Endoscopie et changement de caractéristique*,
§2.3, expressed with the two coefficient fields.

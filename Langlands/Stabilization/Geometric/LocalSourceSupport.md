# Compact support on a section of the source Levi heights

In §3 of Arthur, *A stable trace formula III. Proof of the main theorems*,
pp. 32–33 and 37–39, compact modifications control the support of the
regular values used to construct the local maps. This module derives the
support condition for interpolation from compact support modulo the centre
of the modified integrals. It works on the rational points of the source
Levi with the height and semisimple parameter of `SourceHeight`.

For a common regular point $i$, `SourceCentre.locus` consists of the
points with the same parameter and height as $i$. A support bound using
this set only requires an intersection with the central saturation of a
compact set whenever the value is nonzero.

`compact_section` bounds the part of such a saturation lying over a
height section. The original compact set meets finitely many heights.
For each one choose a central translation into the section. Uniqueness
of the height in the section forces every successful translation at
that height to belong to the same central height fibre. The fibres are
compact by the hypothesis in `SourceCentre`. Multiplying their finite
union by the original compact set gives the bound. In `bound_of_compact`,
the continuous parameter map takes this product to a compact set of
occupied parameters. The two equations defining `locus` put the parameter
of each nonzero corrected row in that image.

`ordinary_bound` takes the union of the compact sets for the modified
ordinary and endoscopic integrals. Outside its central saturation both
vanish on the relevant loci. The identity `add_eval_correction` identifies
their difference with the weighted defect plus the orbital evaluation
of the correction. For `principal_bound`, vanishing of the stable
constant term on unstable tests gives `add_eval_θM` for each input.
The single modified stable integral therefore supplies the bound.
Both applications assume the indicated identities with the original
weighted integrals and support of the modified integrals.

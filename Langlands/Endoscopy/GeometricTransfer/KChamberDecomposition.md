# Real geometric transfer from chamber charts and raw matching

This module combines the chamber argument and the real simultaneous diagram
for the local results of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.4.11(ii), I.5.2 and I.5.7. For a semisimple
representative $s$, the source locus consists of points with semisimple
part stably conjugate to $s$ in the sense of `K.Stable` (I.4.4, (st1),
and I.4.7). `KDiagram.StableFibers` specifies this class using
`KOrbital.stableSemisimpleClass`. Its locus enters the chamber, ray and transpose
constructions. Each elliptic target support lies over a finite union of
stable semisimple classes by `KDiagram.Fibers.finite_classes`, assuming
the class charts, including classification and finiteness of the realized
fiber of the semisimple parameter map.

`ArchOrbital.Chamber.Presentation` packages a finite family of finite-dimensional
chambers, a stage with a complete first countable additive uniformity, the
atlas conditions of `ChamberAtlas`, and a common smooth parameter for the
support locus. It yields closed coefficients. The rays lie over that locus.
When all homogeneous Taylor polynomials vanish, `regular_zero` gives vanishing
of the directional coordinates. Injectivity from the atlas then gives
vanishing in the localized quotient.

`KDiagram.RawMatches.transferGeom` uses the component equations and class
charts of `KClassFiber` to form the sum of the transposes on geometric
distributions with dual measure lines. `surjective` assumes a presentation
for the source and the regular inversion data of `KRayInversion` on its
chamber patches. The resulting directions detect the localized test class,
so the continuous transpose is surjective by `KInversion`.

`decomposition` additionally assumes compatibility of supports, cuspidal
descent and the matrix presentations, comparison and grading hypotheses,
coverage and the local Levi filtration. It applies `decomposition_of_descent`
with the matching equations of the constructed transfer and the detection
just proved. It gives the measured test image, the kernel by induction
relations, the sum expansion and the pairing. The coefficient systems in
`Fibers` may be chosen independently of the detecting presentation. Verification
of the geometric chart, inversion, descent and filtration hypotheses for a
given K-space is separate.

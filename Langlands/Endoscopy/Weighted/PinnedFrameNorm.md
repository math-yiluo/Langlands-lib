# The quotient norm diagram on the tori of a surviving frame

The sequence in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151, includes the map from the connected fixed torus to the quotient. The comparison of the transported central summand and lifted Lie vector in §5.4, pp. 152–153, uses its inverse differential. Here this is the map \(q=w\mathbin{\gg}\pi\) of the [frame logarithm](DiagramFrameLogarithm.md).

For a compact family over a nonarchimedean local field of characteristic zero, fix a surviving descent, covers and [integral bases](PinnedFrameBases.md). `FixedTorus` is a geometric realization of the frame's connected fixed torus on the lower pinning. Its rational inclusion must be the one from the placement of the smaller Levi. `exists_fixedTorus` follows from geometric conjugacy of the two maximal tori.

Fix Lie and inner data for the covering pinning and a geometric root chart on the quotient torus. `Comparison` asks for [ambient transport](FrameAmbientTransport.md), a realization of the source chart, and a `FixedTorus`. On each barred ambient cocharacter the following maps must agree.

* Transport to the lower pinning, use the inverse of the fixed torus identification, apply the quotient map, then use the source torus identification.
* Apply the diagram ambient lattice map followed by the diagram quotient.

The geometric conjugacy argument alone does not establish this compatibility. Given `Comparison`, the lower rational chamber and matching bases produce the shift. `norm` and `central` prove the [norm identity](DiagramNormCoordinates.md) and ambient centrality on cocharacters.

Take a torus match over a normed Galois splitting field of the quotient in the separable closure. Suppose its tangent vector equals the frame logarithm \(Y\). The differential \(dq\) maps \(jY\) to \(Y\), and the placement maps \(jY\) to the chosen smaller Levi vector. Thus `lower_mem` follows by the norm identity. Applying the [ambient centrality calculation](FrameShiftCenter.md) yields the second test in `toral`. For a finite complete ultrametric splitting field of characteristic zero and a quasi-split group `b₀`, `finiteShift` takes the rational source vector from the source realization. The two tests give the [reference pinned shift](PinnedFrameOrigin.md). Assuming simultaneous levels and `PinnedLeviExtensionStatement`, `adjoints` gives its adjoint family.

`exists_pinned` starts instead with `Comparison`, a rational coordinate \(\epsilon\) on the quotient torus, the geometric centralizer root test at \(\epsilon\), regularity at \(\epsilon u\) for the frame exponential \(u\), the group bound on the original endoscopic group `D.H`, quasi-splitness of `b₀`, simultaneous levels and `PinnedLeviExtensionStatement`. The bound passes to the closed source torus. Choose a finite Galois splitting field with the spectral norm, descend the tests and solve for the two Lie coordinates there. The tangent vector is still \(Y\). The construction gives an integral pinned shift with rational upper and lower chambers, the based root comparison and a family of adjoint squares. The splitting field used here may be ramified.

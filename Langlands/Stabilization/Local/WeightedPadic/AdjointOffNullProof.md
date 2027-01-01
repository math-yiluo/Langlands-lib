# Inductive adjoint density away from the null cone

`Langlands.Stabilization.Local.WeightedPadic.adjointOffNull` proves `AdjointOffNullStatement` from `SingularOrbitalReduction`. For a connected reductive group over a characteristic-zero nonarchimedean local field with a continuous unitary character, assume density for every datum with smaller derived Lie dimension. A test in the regular kernel that vanishes on the null cone when the derived dimension is positive then annihilates every covariant form.

## Reduction to the full Lie algebra

[AdjointCenter](AdjointCenter.md) proves `Datum.reduce`. In positive derived dimension the test is extended in the central directions with a compact clopen cutoff. Its support lies where the adjoint endomorphism is not nilpotent, by rational dilation of nilpotent derived vectors. In dimension zero the regular orbit criterion gives the conclusion directly. For smaller groups `Datum.full_density` carries the induction hypothesis to the full Lie algebra.

## A neighborhood of each support point

Let \(x\) lie in the support of the extended test and \(s\) be its semisimple part. Represent the element centralizer of \(s\) by \(j:H\to G\). [AdjointCentralizer](AdjointCentralizer.md) proves that this group is connected reductive and its derived dimension is strictly smaller. The restricted character is continuous and unitary, so the induction hypothesis applies to this datum.

[AdjointNeighborhood](AdjointNeighborhood.md) constructs an invariant clopen neighborhood \(\Omega\) of \(x\) and a clopen centralizer slice \(U\), using [polynomial selection](AdjointSelector.md) and [openness of the orbit map on transverse slices](AdjointOpenness.md). The fibers of \((g,u)\mapsto g\cdot dj(u)\) over \(\Omega\) are the diagonal right \(H\)-orbits. In particular every rational stabilizer of a slice point comes from \(H\). By `regular_up`, points of \(U\) regular in \(\mathfrak h\) map to regular points in \(\mathfrak g\).

## Distributional descent and gluing

`on_centralizer` uses unimodularity of connected reductive rational points for both Haar measures. The complex character is locally constant by the nonarchimedean group property. Thus [AdjointPrincipal](AdjointPrincipal.md) applies with its inverse-character weight in the group integral. Descent takes the covariant form to the slice, while ascent of forms supported on individual regular orbits ensures that the descended test is in the smaller regular kernel. Density on the centralizer therefore gives vanishing for every such ambient test supported in \(\Omega\).

Finally `glue` uses a finite clopen cover of the compact support. Invariant clopen cuts preserve the regular kernel because each cut is constant on each orbit. Adding the resulting vanishing identities completes the proof.

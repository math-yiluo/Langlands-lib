# Kernel fibers of finite trace cylinders

`rightCosetFiber_localSplitTraceChartImage` identifies every fiber through a
point of a split chart image with the special unitary norm congruence subgroup.
Write the given point as \(jz\) with \(j\) in the kernel level and \(z\) in the
central box. If another product \(ly\) lies in the same fiber, injectivity on
the central box forces \(y=z\). In the right-coset coordinates \(k\mapsto kjz\),
the condition \(kj\) lies in the kernel level is equivalent to \(k\) lying in
that level. For a completed order subgroup, the fiber is its intersection with
the kernel by subgroup closure.

`finiteLocalKernelMap` restricts evaluation to the local kernels, and
`finiteLocalCylinderKernelLevel` takes the intersection of the inverse images
of the local kernel levels. `rightCosetFiber_finiteCylinderLevels` identifies a
fiber of a finite adelic trace cylinder with this subgroup. The subgroup uses
the norm congruence levels at the selected places and the intersections with the
completed order subgroups elsewhere.

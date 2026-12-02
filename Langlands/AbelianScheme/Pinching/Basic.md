# The pinching diagram and its twisted modules

`Langlands.AbelianScheme.Pinching` records a scheme \(Y\) with morphisms
\(\pi_i\colon C_i\to Y\) and two branch morphisms from a scheme \(T\)
for each node \(e\). The two composites to \(Y\) agree with a single
morphism \(\tau_e\). Over an open \(U\) of \(Y\), `Pinching.ev` is
evaluation along one branch on \(\tau_e^{-1}(U)\). `Pinching.IsPinching`
requires that pullback of functions on each open identify them with
the component families that take equal values on both branches of
each node.

`Pinching.K` generalizes the compatible families by prescribing a
twisting function \(u_e\) on \(T\) per node. In its sections over \(U\),
the value along the true branch is the value along the false branch
multiplied by \(u_e|_{\tau_e^{-1}(U)}\). Sections are added component by
component, and functions on \(U\) act by their component pullbacks.
The branch equations commute with restriction. Component sheaves
glue the sections, and the branch equations hold on the union by
local equality in the structure sheaf of \(T\).

Under `IsPinching`, a section \(s\) with unit components generates
`K` freely. On each smaller open, componentwise division of a section
by \(s\) gives a family with equal branch values by cancellation of
the common relation. The equalizer gives a unique scalar in the
structure sheaf. `Pinching.isInvertible_K` uses this argument on a
neighborhood of every point when `Pinching.HasLocalUnits` holds.

This is the twisted equalizer for line bundle gluing underlying the
normalization kernel computation. It is the \(\mathcal O_Y\)-module
analogue of the compatible pairs in Ferrand's patching construction
in *Conducteur, descente et pincement*, §2.1 and Théorème 2.2.
[Proof of the kernel statement](../NodalPicardKernelProof.md)

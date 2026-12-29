# Orbital spectra at a height modulo torsion

Arthur, *A stable trace formula III*, §5, Lemma 5.1 (pp. 63–70),
uses central translates of unipotent forms on a parabolic component
at fixed height. See especially pp. 64–65 and 69–70. This version of the
orbital reduction works when exponential twists have fixed only the
height modulo periods and torsion, as in `SourceFreeCut`.

The set `sourceCentralFibre C a` consists of the height classes modulo
periods that project to \(a\) and meet the centre. It is finite by
`sourceFreeProjection_finite`. On tests supported above \(a\), the
orbital form at any central point projecting elsewhere vanishes.
Indeed, split a test into its finitely many cuts by the original height
classes. Each cut vanishes under the given form by `sourceOrbitForm_support`.
This calculation takes place on the ambient test space, so the cuts need
not preserve the parabolic component.

`SourceFreeExpansion` requires the support condition on a component,
stability under pullback by the compact central kernel with scalar action
on the sampled transform, and Fourier densities at a single central
representative for each class in `sourceCentralFibre C a`.
For two central points in the same class write \(z=kuz_0\), where \(u\)
is a period and \(k\) is in the kernel. Pullback and period equivariance
give
\[
 J_{z,j}(f)=\zeta(u)^{-1}J_{z_0,j}(f(k\,\cdot)).
\]
Using the density at \(z_0\), the scalar for \(k\) comes out of the
integral. This proves `SourceFreeExpansion.proportional` simultaneously
for every unipotent label.

Consequently vanishing at the chosen representatives for all labels
implies vanishing at every central translate. The labels are finite by
`finite_unipotent_labels`. With the affine character and invariant
multiplier hypotheses, the representatives paired with these labels give
`SourceFreeExpansion.orbitalSpectrum` for the actual `doubleZeroTests`
of the basis construction. An empty central fibre needs no densities.

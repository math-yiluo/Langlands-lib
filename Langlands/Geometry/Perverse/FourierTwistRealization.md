# Pullbacks of the Fourier kernel under Weil realization

For a map \(z\) from a separated scheme of finite type over a finite field
to the affine plane, `phase` pulls back the arithmetic Fourier kernel.
`phaseRealization` identifies realization after tensoring on the right by
this object with tensoring the realization by the lisse Weil sheaf
\(z^*\mathcal L_\psi(xy)\). This is a natural isomorphism, with neither
a shift nor a Tate twist.

The proof extends the kernel comparison in `FourierKernelWeilComparison`
to arbitrary maps into the plane. `Compared` records the degree-zero
comparison with its structure map explicit. This allows the comparison
for the plane in the over category to be used on the underlying scheme.
`pullComparison` applies the pullback compatibilities for the geometric
fibre with Frobenius and for passage to condensed coefficients.
`pullSingleIso` uses exactness of pullback to identify the derived
pullback of a sheaf in degree zero.

The pulled-back arithmetic kernel is flat since pullback preserves
dualizability. `tensorComparison` uses the monoidal structure on
geometric fibres with Frobenius to transport the sheaf comparison to
tensor functors. The derived comparison then follows from
`weilRealizationLisseTensorIsoOfSheafComparison`.

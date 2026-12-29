# Constant character values on the field test

For a field $F$ with a $k[[t]]$-algebra structure, consider the composite
$\operatorname{Spec} F\to\operatorname{Spec} k[[t]]\to\operatorname{Spec} k$.
Naturality of `Scheme.ΓSpecIso` identifies its pullback on global sections,
after the affine identifications at both ends, with
$$
k \xrightarrow{\mathrm{PowerSeries.C}} k[[t]] \longrightarrow F.
$$
Passing to units gives `tameConstant k F`.

For the compatible tower through $k((t))$, `discTameCentre` uses this
calculation on the values $\psi(m\bmod Q)$ for all elements $m$ of the
character lattice. Extensionality of monoid homomorphisms then gives the
underlying character of [tameCentre](../../Local/TameCentreImage.md).
The Weyl element and field automorphism enter through the target tame
torus. Its underlying character has the same constant formula for each
choice, with no generator hypothesis.

# Relative factors in the measured comparison

Arthur, *A stable trace formula I*, §4, (4.1)–(4.4), normalizes
transfer factors at a finite set of places using a rational base point
and the canonical factors outside the set. `RegularOrbit.Reference`
retains the part of this normalization needed to compare two measured
descents in the restriction and transfer argument of §10.

For a matching pair at \(v\), write the normalized local factor as
\(\Delta_v=\rho_v b_v\), with \(b_v\) the value at the base pair.
`Reference.ofNormalization` uses `TransferData.Normalization.compare`
for the local equality. Applying `factorAt_eq` to the base point
itself and using `global` and `base` gives
\[
   \prod_{v\in V} b_v=(p c)^{-1},
\]
where \(p\) is the global pairing at the base point and \(c\) the
product of the canonical values outside \(V\). Only the base point
is adelic in this calculation. `Reference.direct` treats a matching
system whose factors on the image are all one.

`MeasuredRow.factorLaw_relative` assumes that the orbital weights,
modulus and Jacobian give normalized source scale one. If the relative
factors of a row and its ambient lift satisfy
\(t\rho_v=u\rho'_v\), the scalar in the absolute factor law is
\(u b_v/b'_v\). The target multiplier includes its orbital weight.
`RowChange.relativeWeight` keeps both the target and source scales.
`weight_eq` restores the absolute weight by multiplying by \(b_v\).
`relativeWeight_change` simplifies the relative weight to \(t\rho_v\)
in the normalized case.

`MeasuredDescent.balanced_of_relative` assumes that for paired local
indices the left relative weight is the right one times \(\chi_v\).
It also requires
\[
   \prod_{v\in V}\chi_v=\frac{p_L c_L}{p_R c_R}.
\]
The two base products then give \(\prod_{v\in V}\chi_v b_{L,v}
=\prod_{v\in V} b_{R,v}\). `Ambient.prod_places` reindexes the finite
places and the places of the joint infinite test as the whole of \(V\).
Multiplying the local comparisons proves the equality required by
`Balanced` for every choice of pairs. The argument never divides by
a row sum and imposes no existence of a pair at an empty row.

The normalization data, relative comparison and correction product
are hypotheses. This calculation does not assert compatibility of
arbitrary auxiliary data.

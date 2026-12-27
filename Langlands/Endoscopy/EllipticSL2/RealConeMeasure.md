# The measure in the logarithmic chart

Fix the signed Jordan block \(J\) of `RealConeOrbit` with half-trace
\(x=\pm1\) and sign \(\varepsilon=\pm1\). Let \(\nu\) be a nonzero,
right-invariant Borel measure finite on compact sets on
\(Z_G(J)\backslash G\) for \(G=\mathrm{SL}_2(\mathbb R)\).
Write \((a,b)\) for the upper row of \(g^{-1}Jg\). The map `chart` of
`RealConeChart` is \(q\mapsto(a-x,\log(\varepsilon b))\) on \(b\ne0\).
Define `quotientScale` to be the mass of the preimage of \([0,1]^2\),
converted from extended to ordinary nonnegative reals. Then `map_chart`
and `quotientScale_pos` give
\[
   \mathrm{chart}_*\nu = \operatorname{quotientScale}(\nu)\,dr\,dt,
   \qquad \operatorname{quotientScale}(\nu)>0.
\]

For `ae_chart`, right translate by the upper unipotent with entry \(s\).
If the first column of \(g^{-1}\) is \((u,w)\), the translated upper
entry is \(\varepsilon(u-sw)^2\), zero for at most one \(s\). The column
cannot vanish. The quotient is a continuous image of a σ-compact group,
so \(\nu\) is σ-finite. Interchanging almost-everywhere quantifiers gives
a fixed translation for which almost every point has nonzero upper entry.
Right invariance removes that translation.

Thus a compact set in the plane has preimage contained up to a null set
in its compact image by `chartLift`. Right invariance descends to the
shears and vertical translations calculated in `RealConeChart`.
`haar_of_shear` now gives additive Haar measure on the plane, whose
normalization follows from the unit square. This argument compares any
such supplied quotient measure to the coordinate measure, without
selecting a Haar measure on the centralizer.

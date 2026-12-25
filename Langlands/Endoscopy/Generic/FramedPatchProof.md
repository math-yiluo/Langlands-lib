# Proof of the centralizer volume factor

The theorem `framedPatch` proves `FramedPatchStatement`.

`framedPatch` writes \(M=C^{-1}(L)\), a compact open additive subgroup
because \(C\) is a closed embedding. In `scale`, the additive Haar measures
are divided by the positive masses \(a=dY(L)\) and \(b=db(M)\).
`SplitBC.StabilizerVolume.scaled` then gives the volume powers for all
dilates of both subgroups.

Starting from a compatible triple \((\mu,ds,\nu)\) for \(R\), `frame`
restricts the exponential chart to the stabilizer using
`stabilizerExponential`. Precomposing with the linear homeomorphism
\(E\simeq\ker d\) gives a chart with ambient values \(e(C(z))\).
`exponentialHaar` supplies a positive \(c\) such that \(c\,ds\) agrees
with \(db\) in this chart on small compact open sets.

Put \(q=a/b\), \(r=q^{-1}c^{-1}\). By `IsCompatible.smul_smul`, both
\[
 (\mu,q(c\,ds),r\nu),\qquad (a^{-1}\mu,b^{-1}(c\,ds),r\nu)
\]
are compatible. The first gives an orbit term with the required weight
and frame mass \(q\). Scaling the integral shows that the resulting
distribution is \(rR\).

For the second triple, `small` uses boundedness of each compact subgroup
to put its dilates into the relevant chart neighborhood. The subgroup
\(K=e(t_n L)\) from `exponentialVolumes` represents the orbit piece by
`orbitPatchLift`. Inside the stabilizer it is precisely the image of
\(t_n M\) under \(e\circ C\), since the chart detects the kernel there and
\(C\) commutes with dilation. Thus the normalized additive calculations
give the two exponents. The equality \(\dim E=\dim\ker d\) and rank-nullity
put them in the form required by `OrbitPatch`.

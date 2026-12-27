# Stable limits and individual cone values on real SL₂

For \(x^2=1\) let `Cone.stable` be the sum
\(S_x=D_x^++D_x^-\) of the two cone integrals in `RealConeTransfer`.
Fix \(d<0\), Haar measures on the real group and on the norm-one torus,
and a smooth compactly supported group test \(f_0\).

`exists_forms_fixed_regular_iff` characterizes simultaneous prescription
of the two integrals at both endpoints. Given functions \(p,m\) from
\(\mathbb R\) to \(\mathbb C\), there is one test \(f\) with
`SameRealRegularIntegrals` as \(f_0\) and
\(D_x^+(f)=p(x), D_x^-(f)=m(x)\) at every torus element with imaginary
coordinate zero and real coordinate \(x\) if and only if

\[
 p(x)+m(x)=S_x(f_0)
\]

at every such element. The regular data held fixed include the split
integrals and the elliptic stable sums for all tori in `RealStability`.
The two cone measures use the coordinates and normalization of `RealCone`.

## Proof

`side_neBot` shows that each sign occurs arbitrarily near each endpoint.
Indeed inversion fixes the endpoint and negates the imaginary coordinate.
By `dense_regular`, a neighborhood and its inverse contain a common
regular point. Either this point or its inverse has the required sign.

Write \(b\) for the imaginary coordinate. On \(b>0\),
`Cone.tendsto_groupOrbit` gives the positive cone limit.
`scaled_neg_one` identifies the second representative with the embedding
of the inverse torus element. Thus the negative cone limit applies to
this representative, since inversion preserves \(|b|\).
`tendsto_sum` adds the two limits and obtains

\[
 |b|\,\mathrm{ellipticSum}_\mu(-1,z,f)
 \longrightarrow \mathrm{RealPlane.scale}(\mu,d)\, S_x(f).
\]

Here `ellipticSum` is taken before dividing by torus mass.
`sum_eq` uses the compatible measures from `exists_realTransfer`,
`Geometric.stableIntegral_eq` and `CompatibleOrbits.orbitValue_eq`
to recover its equality by cancelling the common positive torus mass.
Uniqueness of the limit and positivity of the plane scale give
`stable_eq`, proving necessity.

For sufficiency use `exists_signed_fixed_regular` with \(v=p-m\).
The resulting test already has the requested difference. Its sum is
fixed by `stable_eq`, so addition and subtraction recover each value.

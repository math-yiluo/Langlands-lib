# Proof of normalization on shrinking cells

The theorem `normalizedPatch` proves `NormalizedPatchStatement`.

**The given presentation.** The hypothesis `QuotientOrbital μ x R` supplies
a Haar measure \(ds\) on the stabilizer \(S\) of \(x\), right invariant, and a
measure \(\nu\) on \(S\backslash G\) compatible with \((\mu,ds)\)
(`IsCompatible`), such that every orbit function of a Schwartz–Bruhat test
is \(\nu\)-integrable and \(R(f)\) is the orbital integral of \(f\) for
\(\nu\).

**The constants.** Apply `exponentialVolumes` (the proof of
`ExponentialVolumesStatement`) to the data \(i,\rho,e,x,d,L\) and to the
two Haar measures \(\mu\) and \(ds\). It gives positive \(a,b\) such that,
for every sequence \(t_n\to 0\) in \(F^\times\), eventually the set
\(e(t_nL)\) is a compact open subgroup \(K_n\) of \(G\) with
\[
 (a\mu)(K_n)=|t_n|^{\dim_F Y},\qquad
 (b\,ds)(K_n\cap S)=|t_n|^{\dim_F\ker d},
\]
where \(|t_n|\) is `dilationRadius (t n)`, the Haar modulus of \(t_n\)
acting on \(F\). Put \(r=a/b>0\). These
constants depend only on the data of the statement, not on \(B\) or on the
sequence, which is why one \(r\) serves for all of them.

**The rescaled distribution.** For every test \(f\), \((rR)(f)\) is the
orbital integral of \(f\) for \(r\nu\): the integral against an
\(\mathbb R_{\ge 0}\)-multiple of a measure is that multiple of the integral
(`integral_smul_nnreal_measure`). Integrability of the orbit functions for
\(r\nu\) follows from integrability for \(\nu\)
(`Integrable.smul_measure_nnreal`).

**Two compatible triples.** `IsCompatible.smul_smul` turns a compatible
triple \((\mu_G,\mu_H,\nu)\) into the compatible triple
\((a'\mu_G,b'\mu_H,(a'/b')\nu)\) for nonzero \(a',b'\). With
\((a',b')=(1,r^{-1})\) it gives \((\mu,r^{-1}ds,r\nu)\); since
\(r^{-1}ds\) is again a right invariant Haar measure on \(S\), this proves
`QuotientOrbital μ x (r • R)` with the original group measure \(\mu\).
With \((a',b')=(a,b)\) it gives \((a\mu,b\,ds,r\nu)\), and these are the
measures used for `OrbitPatch`.

**The patches.** Fix a compact open subgroup \(B\) matching \(L\) under
\(d\) and a sequence \(t_n\to 0\). The space \(Y\) is complete, being
finite dimensional over the complete field \(F\), so `orbitPatchLift` (the
proof of `OrbitPatchLiftStatement`) applies: eventually, for every
\(g\in G\),
\[
 g^{-1}x-x\in t_nB \iff g^{-1}x=k^{-1}x \text{ for some } k\in e(t_nL).
\]
For the indices where this holds and the conclusion of
`exponentialVolumes` holds, rewrite \(e(t_nL)\) as the subgroup \(K_n\).
This is the orbit condition of `OrbitPatch` for the cells
\(\{z : z-x\in t_nB\}\). The stabilizer volume is the second identity
above, with exponent \(m=\dim_F\ker d\). The group volume is the first
identity, after rank–nullity
\(\dim_F\ker d+\dim_F\operatorname{im} d=\dim_F Y\)
(`LinearMap.finrank_range_add_finrank_ker`) rewrites the required exponent
\(m+\dim_F\operatorname{im} d\) as \(\dim_F Y\).

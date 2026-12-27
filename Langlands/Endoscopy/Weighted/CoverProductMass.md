# Projected mass from the central product

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146, uses the connected centre and the simply connected cover
in the comparison of measures. The following index formula separates the
contribution of the integral kernel from the contribution of a compact
stabilizer.

Write \(f(a,b)=z(a)j(b)\) for a homomorphism \(Z\times H\to G\).
Let \(W\) be a subgroup of \(Z\) and let \(K\) contain \(z(W)\). Define
\[
 d(K)=[K:f(W\times j^{-1}K)]
\]
by `productIndex`, with the usual `relIndex` convention of zero for
infinite index. If \(q\) has kernel \(j(H)\), the preimage of \(qz(W)\)
in \(K\) is exactly \(f(W\times j^{-1}K)\). Indeed if \(q(x)=qz(a)\)
with \(a\in W\), then \(z(a)^{-1}x\in K\cap j(H)\).
Thus `productIndex_eq_projected` gives \(d(K)=[qK:qz(W)]\).
For a second subgroup \(U\) containing \(z(W)\) and \(d(K)\ne0\),
`projectedMass_eq_productIndex` uses `projectedMass_of_level` with
the two subgroups interchanged and takes reciprocals, giving
\(\operatorname{projectedMass}(qK,qU)=d(K)/d(U)\) in the nonnegative
reals. This equality uses total division. Interpreting both indices
as finite requires finiteness also on the \(U\) side.

For `RationalLie.CoverReduction`, take \(W,J,K\) from the three integral
models and assume the cover model is reductive. The two morphisms of
models send integral points to integral points. The residue group of the
target is finite by compactness and openness of the first congruence
subgroup. The connected reductive special fibers of the source models
allow `residueCount` to be applied to the residue isogeny. Hence
`CoverReduction.integral_index` obtains
\([K:f(W\times J)]=\#(\ker f\cap(W\times J))\ne0\) from
`EtaleProductFibers.integral_index`. When \(J=j^{-1}K\),
`CoverReduction.projected_mass` substitutes this order for the numerator
in the preceding formula. The remaining index depends on \(U\).

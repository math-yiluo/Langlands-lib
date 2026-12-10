# Finite-place normalized intertwining integrals

`KPFinitePlaceIntertwiningNormalizationStatement` concerns a principal series of the local Kazhdan–Patterson cover at a finite place \(v\) of a number field. Its central character is the finite-place restriction of an adelic power-center character with exponent \(\ell\). The Hecke characters \(\chi_{ij}\) present the corresponding adelic root-power characters. The statement allows any local splitting data for the principal series and any additive Haar measure on the local field.

The parameter \(\nu\) deforms the section by the unramified character with uniformizer parameters `kpFiniteHeightParameter v (ν i)`. For a Weyl permutation \(w\), the coordinate integral evaluates the deformed section at \(g^{-1}u(X)x\), where \(g\) projects to \(w\), \(u(X)\) is the lifted inversion-coordinate unipotent, and \(x\) is arbitrary. It uses the product of the chosen Haar measures over the roots inverted by \(w\) and converges absolutely when
\(\ell_j+\operatorname{Re}\nu_j<\ell_i+\operatorname{Re}\nu_i\) for every such root \((i,j)\).

On that chamber, multiplying the integral by
\[
\prod_{(i,j)\in\operatorname{Inv}(w)}
\left(1-\operatorname{coeff}\bigl(\chi_{ij},v,n(\nu_i-\nu_j)\bigr)\right)
\]
gives the restriction of an entire scalar function of \(\nu\). Each factor is the reciprocal of the local Hecke \(L\)-factor, with value \(1\) for a ramified local character.

`kpFinitePlaceIntertwiningNormalization` uses the Laurent polynomial for the regularized coordinate integral in `KPIntertwiningRationalityProof`. Evaluating that polynomial at the nonvanishing exponential height parameters gives the entire function. The finite-place height comparison identifies the twisted central and root characters. Their values at the uniformizer give the chamber condition, and the finite Tate factor identities identify the regularizing factors with the reciprocal Hecke factors.

The local rational continuation comes from Kazhdan and Patterson, *Metaplectic forms* (1984), Proposition I.2.3(b) and the continuation on printed p. 66. The adelic parameter and reciprocal Hecke factors are obtained by restricting the power-center height deformation to the finite place.

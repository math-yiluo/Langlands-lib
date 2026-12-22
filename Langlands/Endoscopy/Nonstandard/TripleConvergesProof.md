# Convergence of orbital integrals over regular stable toral classes

`Langlands.Endoscopy.Nonstandard.stableFamilyConverges` proves
`StableFamilyConvergesStatement`: for a characteristic-zero nonarchimedean local
field `F`, a pinned group `A`, an ambient Haar measure `dg`, a regular toral
point `X` and any `StableFamily dg X`, the orbital integral of every
compactly supported locally constant test over each rational orbit of the family
is absolutely convergent.

## Regularity of the class

`stableToralClass_isRegularToral` shows that every `Y` in
`stableToralClass A.pin X` satisfies `RationalLie.IsRegularToral A.group Y`
when `ToralRegular X`. Membership in the class gives a torus tangent vector
`t` whose character values are the values of `X` and a geometric conjugator
`g` that moves the extension of `Y` to the toral vector of `t`. The witnesses
for `IsRegularToral` are the field `K` of the pinning data, the split pinning
`A.pin.toSplitPinning`, the vector `t` and the conjugator `g`. The root values
of `t` are the values `X (root i)`, which `ToralRegular X` makes nonzero.

## Proof of convergence

1. `A.group` is connected reductive, by `IsConnectedReductive.of_fieldExtension`
   applied to the connected reductive base change in the pinning data.
2. Each point `D.point i` lies in the class, so it is regular toral, and
   `RationalLie.regularToralOrbitClosed` shows that its rational adjoint orbit
   is closed.
3. The Lie algebra is homeomorphic to `Fin d → F` through the linear coordinates
   `Lie.coordinateEquiv (Lie.finiteCoordinates A.group) F`, because linear maps
   between module topologies are continuous. So the Lie algebra is Hausdorff and
   locally compact. The group of rational points is locally compact and second
   countable, hence σ-compact, and it acts continuously
   (`RationalLie.adjoint_continuous`).
4. `RationalLie.closedOrbitEmbedding` then makes the orbit map from the
   quotient by the stabilizer to the Lie algebra a closed embedding. The orbit
   function of `f` is `f` composed with this embedding. It is continuous, and it
   has compact support because `f` does and the embedding is closed.
5. The quotient measure of `D.measures i` is regular (the `regular` field of
   `QuotientIntegration.IsCompatible`), so it is finite on compacts. A
   continuous compactly supported function is then integrable.

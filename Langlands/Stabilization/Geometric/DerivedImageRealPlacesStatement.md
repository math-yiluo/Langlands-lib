# The derived image in first cohomology at the real places

`Langlands.Stabilization.Geometric.DerivedImageRealPlacesStatement` states
injectivity of localization at the real places on
\[
  \operatorname{im}\big(H^1(F,D) \longrightarrow H^1(F,G)\big).
\]
Here `F : Type` is a number field, `G` is connected reductive over `F`, and
`IsDerivedSubgroup d` identifies `d : D ⟶ G` with the full derived subgroup.
The group `D` is simply connected. The conclusion concerns equality in
`H¹(F,G)` and makes no assertion of equality in `H¹(F,D)`.

## Cocycle conventions

The cochains `p` and `q` on the absolute Galois group of `F` are locally
constant with values in `D` on `barSpec F`. The action of `σ` on a point is
precomposition by `galArrow σ`, as in [Frame](Frame.md). Both cochains obey
\(u_{στ}=u_σ\,σ(u_τ)\). Their images in `G` by composition with `d.hom.hom`
are `P` and `Q`.

For every real infinite place `w` and proof `hw` of its reality, take the
completion `K = AtPlace F (.inl w)` and the given `ClosureMap` `c w hw`
from [LocalProduct](LocalProduct.md). A localized value `Pᵥ σ` is obtained
by evaluating `P` at the restriction of `σ` and precomposing the resulting
point by the closure embedding. Likewise for `Qᵥ`. On points of `G` over
the local closure the action is precomposition by the image of `galArrow σ`
under `Over.map (algebraBaseMap F K)`.

Assume there is one point `x` over each such local closure satisfying
\(Q_{v,σ}=xP_{v,σ}σ(x)^{-1}\) for all local automorphisms. The conclusion
is a point `y` over the global closure with \(Q_τ=yP_ττ(y)^{-1}\) for every
`τ`. There are no finite or complex place hypotheses. For a totally imaginary
field the local condition is empty.

## Mathematical origin

This is an internal consequence of real detection for simply connected groups
and simultaneous approximation for tori. The finite-cover construction in
[RationalReductiveHassePrincipleReduction](../../GroupScheme/Rational/RationalReductiveHassePrincipleReduction.md)
compares two classes by taking their difference in an inner twist. In this
case both classes already come from `D`, so the difference maps to the unit
in the cocenter. No Hasse principle for that torus is required. The
[family kernel reduction](../../GroupScheme/Rational/DerivedQuotientHasseKernel.md)
allows all real places to be used together. For a maximal torus of the twist
surjecting onto the cocenter, `realQuotientPointApproximation` supplies the
common rational correction to the local quotient points. The kernel remains
simply connected, so `simplyConnectedRealPlacesInjectivity` applies to it.
This module only states the result.

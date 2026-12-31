# The spherical return product for quasi-split even special orthogonal groups

`Langlands.Global.EvenOrthogonalSphericalNormalizationStatement` isolates
the spherical scalar comparison used away from the distinguished place
in the global argument of Arthur, *The endoscopic classification of
representations: orthogonal and symplectic groups* (2013), §2.3, pp. 82,
84–85. The namespace is `Langlands.Global.EvenOrthogonalGroupScheme`.

In (2.3.15) take the third parabolic equal to the first. After removing
the normalizations the resulting scalar comparison on the spherical
section is the product of the two unnormalized intertwining constants
against the product of the two normalizing factors. The formulation here
uses a one-variable deformation to make this a comparison of meromorphic
germs. It also asks for existence of the continuations of the two
special-spherical integrals. This is a statement of these inputs.

## Local data and the parameter

The field \(F\) is p-adic. The group is \(G=\mathrm{SO}_{2m+2}(d_u)\)
with its standard Levi \(M\) specified by cuts \(c\) without a wing.
The labels of the widened cuts specify two parabolics \(Q,R\).
`IsSpecialCompactExtension` relates the special maximal compact \(U\) of
\(G(F)\) to the prescribed special maximal compact of the smaller even
orthogonal factor of \(M\). The comparison is required for every such
extension. Its existence is a separate statement.

The coordinates \(t_i\) of the character are indexed by \(0\le i\le m\).
Write \(u_i=\operatorname{unr}(t_i)\) for `Weil.Local.unramifiedCharacter`
with `CommonClosureSpectral.baseDegree` on `DeligneHenniart.baseExtension F`.
It takes value \(t_i\) on elements of degree one.
Let \(\eta\) be the character of the
discriminant extension, read as trivial when absent. `IsSphericalLeviParameter`
specifies the trace of each weight space \(X_\chi\) on every
\((w,x)\in W_F\times\mathrm{SL}_2(\mathbf C)\). For each \(i\) include

* \(u_i(w)\) in the weight obtained by restricting \(+\epsilon_i\),
* \(u_i(w)^{-1}\) in the weight obtained by restricting \(-\epsilon_i\),
  with the additional multiplier \(\eta(w)\) on the last negative axis.

Restriction uses `Even.level` of the flag and the chosen splitting root.
Contributions of equal weight are added. The trace is independent of \(x\).
In particular evaluation at the identity fixes every dimension.
The equality is imposed on the whole Weil group and detects the ramified
quadratic character even when inertia acts nontrivially.

If \(d_u\) is a square, the root \(\rho\) used in `Even.frame` must be
the image of the chosen \(z\in F\) defining the torus coordinate. The
binary plane contributes \(u_m,u_m^{-1}\). In the nonsplit case
`IsSphericalDatum` requires \(t_m=1\), and the two contributions are
\(1,\eta\). The negative and positive axes in the split case are
restricted separately, including when the residual group is a split
two-dimensional special orthogonal group.

## The identity

Let \(t(s)\) be `chamberDeformation` from \(Q\) to \(R\). The statement
requires \(A,B\) satisfying `IsSphericalChamberFactor` for the forward
and reverse orders. Each is fixed by agreement on a right half-plane
with the absolutely convergent integral against `evenOrthogonalArthurMeasure`
for the supplied self-dual Haar measure. Since the reverse deformation
uses the opposite direction, \(A(s)\) and \(B(-s)\) correspond to the
same \(t(s)\).

For all \(s\) in a punctured neighbourhood of zero, for every family
of weight spaces as above for \(t(s)\) and every compatible family of
continuous Weil–Deligne pairs in `ArthurNormalization.BlockPairs`, the
statement requires
\[
 A(s) B(-s) =
 \operatorname{chamberNormalizingFactor}(R,Q)\,
 \operatorname{chamberNormalizingFactor}(Q,R).
\]
The factors use `ArthurNormalization.normalizingFactor` with
`frameWeightData`. They take zero additional twist because the pairs
already contain the deformation. Thus the block exponents vanish
independently of the supplied array of block characters. `IsBaseCharacter`
connects the additive character for the integral to that of the factor
conventions. The product uses both orders and is invariant under
interchanging the raw factors.

The equality on the punctured neighbourhood avoids multiplication of
point values assigned by convention at poles. The statement does not
identify the individual continued integrals with individual normalizing
factors. It concerns the spherical vector and these explicit parameters,
and supplies no identity for arbitrary representations at the distinguished
place.

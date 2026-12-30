# Determinant covariance of paired operators on generators

Under the hypotheses of [DeterminantCovarianceStatement](DeterminantCovarianceStatement.md),
`determinantCovariance` constructs a single equivalence
\(E:\chi\otimes I(c)\simeq I(d)\) for each residual class \(c\). Write
\(T_c(n)\) for `pairedOp` and \(\delta_x(n)\) for `detCharacter` evaluated
on the component of \(n\). For every residual generator and every good
reflection, the equivalence satisfies
\[
 T_d(n) E f = \delta_x(n)\,E(T_c(n)f).
\]
The two kinds of generator get their signs from different factors of the
paired operator, which applies the normalized operator first and the Levi
extension second.

## One equivalence for all generators

[extensionDeterminant](ExtensionDeterminant.md) gives compatibility of the
component determinants under block inclusion. For each \(c\) it also gives
\(d\) and a linear equivalence \(e\) of inducing spaces that intertwines
the parabolic actions after twisting by \(\chi\). The extension comparison
for this same \(e\) applies to both pairs \((1,e_k)\) and \((w_j,0)\) used
below. Away from split \(O(0)\), `GeneratorMatching` supplies the required
matches. At that endpoint `extensionDeterminant` uses `TrivialEndpoint`
and requires no matching data.

The kernel of \(\chi\) is open because it contains the open identity
subgroup. The lemma `smooth_project` obtains smoothness of the target
inducing representation from the external tensor products and pullback
along the continuous Levi projection. Using closedness of the parabolic,
[weylTwist](WeylTwistProof.md) now gives \(E\) with
\((Ef)(g)=\chi(g)e(f(g))\). We compare the sections pointwise at \(g\).

## Residual generators

For the generator of the class of \(e_k\), `NormalizedUnit` makes the
normalized operator the identity for both \(c\) and \(d\). Move \(\chi(g)\)
through the extension by linearity. Commuting the extension past \(e\) at
\((1,e_k)\) contributes \((-1)^{\det_y(e_k)}\), where \(y\) is the residual
parameter. By `componentHom_residual` and determinant compatibility on the
block inclusion, this is exactly \(\delta_x(n)\).

## Good reflections

At \((w_j,0)\) the residual determinant vanishes, so the extension commutes
with \(e\). Let \(\dot w_j\) be the chosen lift and \(N_c,N_d\) the two
normalized operators. `ReflectionIntegral` gives a common Weyl kernel for
both classes with integrating subgroup in \(\ker\chi\). The comparison in
`weylTwist` therefore gives
\[
 (N_d(Ef))(g)=\chi(\dot w_j^{-1})\chi(g)\,e((N_cf)(g)).
\]
Inversion preserves membership in the identity subgroup. Hence `inverse_sign`
can apply [reflectionSign](ReflectionSign.md) in the supplied chart to
identify \(\chi(\dot w_j^{-1})=\chi(\dot w_j)=\delta_x(n)\). Moving both
scalars through the extension gives the claimed covariance.

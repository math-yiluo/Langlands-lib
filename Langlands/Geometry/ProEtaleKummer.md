# The Kummer sequence of compatible roots

Let \(X\) be a scheme and let \(\ell>0\) be an integer invertible on \(X\).
On the small pro-étale site, let \(U\) denote the inverse limit of the tower
of copies of \(\mathbf G_m\) with transition \(u\mapsto u^\ell\). At level
\(n\), the subgroup \(\mu_{\ell^n}\) consists of units killed by the
\(\ell^n\)-power map. These inclusions commute with transitions.

`Langlands.Geometry.ProEtaleKummerStatement` asserts short exactness of
\[
  0\longrightarrow \varprojlim_n \mu_{\ell^n}\longrightarrow U
    \xrightarrow{\pi_0} \mathbf G_m\longrightarrow 0.
\]
It also asserts the two projection identities giving a map to the finite
Kummer sequence at each level. The first two vertical maps are the level
\(n\) projections, and the last is the identity. In particular
\((\pi_n(u))^{\ell^n}=\pi_0(u)\). The sheaf of units is written additively
in Lean, so the power maps are natural number multiples of the identity.

This is an auxiliary construction for the hyperplane class used in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.5.1, p. 122. The
connecting map of this sequence can be applied to the class of a line
bundle. Its finite-level ingredients are the Kummer sequence
`AlgebraicGeometry.ProEtale.cartierProKummerComplex` and the tower
`AlgebraicGeometry.Scheme.ProEt.rootsOfUnityTower` of WeilConjectures.
The assertion concerns abelian sheaves before extension of coefficients.

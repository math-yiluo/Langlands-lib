# Change of variables from the unipotent radical to its Lie algebra

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146 after (4). After writing \(g = luk\),
Waldspurger puts \(Z = \mathrm{Ad}(l^{-1}a^{-1})X_{SC}\), an element of the Lie
algebra of the Levi, and changes variables \(u \mapsto N =
\mathrm{Ad}(u^{-1})Z - Z\) on \(U_{Q_L}(F)\). He records that this replaces
\(du\) by \(|D^{L_{sc}}(X_{SC})|^{1/2}|D^{G_{SC}}(X_{SC})|^{-1/2}\,dN\), where
\(dN\) gives volume one to the integral lattice of \(\mathfrak u_{Q_L}\). The
statement here is the change of variables itself, with the factor written as
\(|\det(\mathrm{ad} Z|\mathfrak u)|^{-1}\). Its comparison with the
discriminants, \(|\det(\mathrm{ad}Z|\mathfrak u)|^2 =
|D^G(Z)|/|D^L(Z)|\), is a separate linear-algebra fact.

## Setting

As in the module `Langlands.Endoscopy.Weighted.LeviIwasawa`: \(F\) is a
nonarchimedean local field, \(G\) a connected reductive group over \(F\),
`M : GroupScheme.IntegralModel 𝒪[F] F G` an integral model with connected
reductive special fibre, \(\chi\) a cocharacter of the model and \(\lambda\) its
generic cocharacter `M.genericCocharacter χ`; \(K\) is `M.integralPoints`.

- `RationalLie.Space G` is the Lie algebra \(\mathfrak g\) of \(G\) (the
  tangent kernel at \(F\)) with its bracket; \(G(F)\) acts on it by the adjoint
  action `RationalLie.rationalAdjoint`, \(g \cdot Y = \mathrm{Ad}(g)Y\), and
  `RationalLie.lattice M` is the integral Lie lattice \(\mathfrak g_{\mathcal O}\)
  of the model. Here \(\mathfrak g\) carries the module topology over \(F\) and
  its Borel \(\sigma\)-algebra.
- `unipotentLie M χ` is the Lie algebra \(\mathfrak u\) of the dynamic unipotent
  radical \(U = U_G(\lambda)\): the image of the differential of the inclusion
  `Dynamic.Affine.unipotentHom λ`. It carries the subspace structures.
- `leviLie M χ` is the differential of the inclusion of the Levi
  \(L = Z_G(\lambda)\) (`M.cellLeviHom χ`), a Lie algebra map
  \(\mathfrak l \to \mathfrak g\).
- \(U(F)\) is `IntegralModel.subgroupFunctorPoints (Dynamic.unipotent λ)` with
  the subspace topology of `rationalPointTopology F` and its Borel
  \(\sigma\)-algebra.
- The affineness instance arguments for \(L\) and \(U\) hold for closed subgroups
  of \(G\) and only make the Lie algebras available.

## Statement

`UnipotentPushforwardStatement` asserts: let \(du\) be a Haar measure on \(U(F)\)
with \(du(U(F)\cap K) = 1\) and \(dN\) a Haar measure on \(\mathfrak u\) with
\(dN(\mathfrak u \cap \mathfrak g_{\mathcal O}) = 1\). Let \(Z\) be the image
of an element \(z\) of the Levi Lie algebra, so that \(\mathrm{ad} Z\)
preserves \(\mathfrak u\) (the argument `hu`), and assume
\(\det(\mathrm{ad}Z|\mathfrak u) \ne 0\). Then for every measurable
\(\varphi \colon \mathfrak g \to [0,\infty]\),
\[
\int_{U(F)} \varphi(\mathrm{Ad}(u^{-1})Z - Z)\,du
  = |\det(\mathrm{ad}Z|\mathfrak u)|^{-1} \int_{\mathfrak u} \varphi(N)\,dN,
\]
with the normalized absolute value
`LocalField.residueNormalizedAbsoluteValue F`.

## Mathematical justification

The map \(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) takes values in \(\mathfrak u\)
and commutes with conjugation by \(\lambda(t)\), since \(\lambda\) centralizes
\(Z\). Over \(\mathcal O\) the unipotent radical of the integral cocharacter is
isomorphic, equivariantly for \(\mathbb G_m\), to the affine space of its Lie
algebra \(\mathfrak u_{\mathcal O} = \mathfrak u \cap \mathfrak g_{\mathcal O}\)
graded by the positive weights of \(\chi\), with differential the identity at
the origin. In these coordinates the weight-\(i\) component of the map is
\(-\mathrm{ad}Z\) applied to the weight-\(i\) coordinate plus a polynomial in
the coordinates of smaller weight. The map is therefore a bijection with
constant Jacobian \(\pm\det(\mathrm{ad}Z|\mathfrak u)\), and the coordinate
isomorphism carries \(U(F)\cap K\) onto \(\mathfrak u_{\mathcal O}\), which
matches the two normalizations.

For \(G = \mathrm{SL}_2\), \(U\) upper unipotent and \(Z =
\mathrm{diag}(a,-a)\): \(\mathrm{Ad}(u^{-1})Z - Z\) has upper entry \(2ax\) for
\(u\) with upper entry \(x\), and \(\det(\mathrm{ad}Z|\mathfrak u) = 2a\).

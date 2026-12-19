# Levi descent of the weighted Lie integral of the integral lattice

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146 after (4) to p. 147. For a Levi subgroup
\(L\) and a rational representative \(a\), Waldspurger writes the weighted
integral over \(G_{X,sc}(F)\backslash G_{SC}(F)\) of
\(1_{\mathfrak k_{SC}}(\mathrm{Ad}(g^{-1})X_{SC})\,v_{Q_L}(g)\) as an integral
over \(l u k\), integrates out \(k\), replaces \(u\) by
\(N = \mathrm{Ad}(u^{-1})Z - Z\) with \(Z = \mathrm{Ad}(l^{-1}a^{-1})X_{SC}\),
splits the lattice condition on \(Z + N\), and obtains the weighted integral on
\(L_{sc}\) with the factor
\(|D^{L_{sc}}(X_{SC})|^{1/2}|D^{G_{SC}}(X_{SC})|^{-1/2}\). The statement here is
the resulting identity between normalized weighted Lie integrals, on the actual
rational points of a connected reductive group with a hyperspecial model and the
Levi of an integral cocharacter.

## Setting

- \(F\) is a nonarchimedean local field of characteristic zero, as in
  Waldspurger's setting, and \(G\) a connected reductive group
  over \(F\) (`GroupScheme.IsConnectedReductive G`), with affine underlying
  scheme of finite type.
- `M : GroupScheme.IntegralModel 𝒪[F] F G` is an integral model whose special
  fibre over the residue field is connected reductive, so that
  \(K = G(\mathcal O)\) (`M.integralPoints`) is hyperspecial.
- \(\chi\) is a cocharacter of the integral model, \(\lambda\) its generic
  cocharacter `M.genericCocharacter χ`, \(L = Z_G(\lambda)\) is `M.cellLevi χ`
  with inclusion `M.cellLeviHom χ`, and \(U = U_G(\lambda)\) is the dynamic
  unipotent radical, whose rational points are
  `IntegralModel.subgroupFunctorPoints (Dynamic.unipotent λ)`. The parabolic
  \(LU\) plays the role of Waldspurger's \(Q_L\).
- The Lie algebras are `RationalLie.Space G` and `RationalLie.Space L` with the
  adjoint actions `RationalLie.rationalAdjoint` of the rational points, and
  \(e\colon \mathfrak l \to \mathfrak g\) is the differential
  `GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F` of \(L \to G\).
  \(\mathfrak k\) is the integral Lie lattice `RationalLie.lattice M`.
- Rational points carry `rationalPointTopology F` and its Borel
  \(\sigma\)-algebra; the left quotients carry Borel \(\sigma\)-algebras.

## Statement

`LeviDescentActualStatement` asserts the following. Let \(x \in \mathfrak l\)
with \(D^G(e\,x) \ne 0\) (`lieDiscriminant`), and assume that
\(\mathfrak g_{e x} \subseteq e(\mathfrak l)\), where
\(\mathfrak g_{e x} = \{y \in \mathfrak g : [e\,x, y] = 0\}\), and that the
stabilizer \(H\) of \(e\,x\) in \(G(F)\) is closed and is the image of the
stabilizer \(H_L\) of \(x\) in \(L(F)\). Let

- \(dg\), \(dl\) be Haar measures on \(G(F)\), \(L(F)\) with \(dg(K) = 1\) and
  \(dl(L(F)\cap K) = 1\);
- \(dh\), \(dh_L\) be left and right invariant Haar measures on \(H\), \(H_L\)
  with \(dh\) the image of \(dh_L\);
- \(\nu\), \(\nu_L\) be quotient measures on \(H\backslash G(F)\) and
  \(H_L\backslash L(F)\) compatible with \((dg, dh)\) and \((dl, dh_L)\)
  (`QuotientIntegration.IsCompatible`);
- \(Y\), \(Y_L\) be families of points of real Euclidean spaces indexed by the
  two quotients, with Haar measures \(dv\), \(dv_L\), whose Arthur weights
  (`arthurWeight`, the volume of the convex hull) satisfy
  \[
  \operatorname{vol}(Y(H\,l\,u\,k)) = \operatorname{vol}(Y_L(H_L\,l))
  \qquad (l \in L(F),\ u \in U(F),\ k \in K),
  \]
  and are measurable;
- the orbit functions \(H g \mapsto 1_{\mathfrak k}(g^{-1}\cdot e\,x)\) and
  \(H_L l \mapsto 1_{e^{-1}\mathfrak k}(l^{-1}\cdot x)\) be measurable.

Then
\[
\mathrm{weightedLieIntegral}_{G(F)}(e\,x, \nu, dv, Y, 1_{\mathfrak k})
 = \mathrm{weightedLieIntegral}_{L(F)}(x, \nu_L, dv_L, Y_L, 1_{e^{-1}\mathfrak k}),
\]
that is,
\[
|D^G(e\,x)|^{1/2}\int_{H\backslash G(F)} 1_{\mathfrak k}(g^{-1}\cdot e\,x)\,
  \operatorname{vol}(Y(g))\,d\nu(g)
 = |D^L(x)|^{1/2}\int_{H_L\backslash L(F)} 1_{\mathfrak k}(e(l^{-1}\cdot x))\,
  \operatorname{vol}(Y_L(l))\,d\nu_L(l).
\]

In §4.4 the group is \(G_{SC}\), \(e\,x = \mathrm{Ad}(a^{-1})X_{SC}\), \(H =
G_{X,sc}(F)\) lies in \(L_{sc}(F)\), \(Y\) is the \(Q_L\)-face weight and
\(Y_L\) the Levi weight; \(e^{-1}\mathfrak k = \mathfrak k \cap \mathfrak l\).

## The hypotheses kept in the statement

- The two centralizer conditions hold when \(e\,x\) is regular semisimple:
  then \(\lambda\) takes values in the torus \(G_{e x}\), so
  \(G_{e x} \subset L\) and \(\mathfrak g_{e x} = \operatorname{Lie}(G_{e x})
  \subseteq \mathfrak l\). In §4.4 they express \(G_{X} \subset L\) for the
  Levi subgroups \(L\) that occur. Both are assumed rather than derived:
  deriving the Lie algebra condition from the group condition needs the
  density of rational points in the centralizer.
- The stabilizer is closed because the adjoint action is continuous; the
  quotient integrals use this. It is assumed.
- The weight identity is the face-weight input of §4.4 (the weight
  \(v_{Q_L}(luk)\) depends only on \(l\)); it is assumed.
- The measurability conditions only make the Bochner integrals meaningful; the
  orbit functions are locally constant because \(\mathfrak k\) is open and
  closed.

## Mathematical justification

1. Iwasawa: by \(G(F) = L(F)U(F)K\) and the normalizations
   \(dg(K) = dl(L(F)\cap K) = du(U(F)\cap K) = 1\),
   \(\int_{H\backslash G(F)}\Phi\,d\nu = \int_{H_L\backslash L(F)}\int_{U(F)}\int_K
   \Phi(H\,l\,u\,k)\,dk\,du\,d\nu_L\).
2. The integrand at \(l u k\) is \(1_{\mathfrak k}(k^{-1}u^{-1}\cdot Z)\,
   \operatorname{vol}(Y_L(l))\) with \(Z = e(l^{-1}\cdot x)\); \(K\) preserves
   \(\mathfrak k\), so the \(k\)-integral is \(1\).
3. Unipotent change of variables: \(u \mapsto u^{-1}\cdot Z - Z\) maps \(du\)
   to \(|\det(\mathrm{ad} Z|_{\mathfrak u})|^{-1}dN\) on \(\mathfrak u\), where
   \(dN(\mathfrak k\cap\mathfrak u) = 1\); \(\mathrm{ad} Z\) is invertible on
   \(\mathfrak u\) because \(\mathfrak g_Z\), a conjugate of
   \(\mathfrak g_{e x}\) by an element of \(L(F)\), lies in \(\mathfrak l\).
4. Discriminant: an invariant pairing between \(\mathfrak u\) and the opposite
   radical \(\bar{\mathfrak u}\) gives
   \(D^G(Z) = D^L(l^{-1}\cdot x)\,(-1)^{\dim\mathfrak u}
   \det(\mathrm{ad}Z|_{\mathfrak u})^2\), and discriminants are invariant under
   \(L(F)\); hence
   \(|\det(\mathrm{ad} Z|_{\mathfrak u})|^{-1} =
   |D^L(x)|^{1/2}|D^G(e\,x)|^{-1/2}\).
5. Lattice: \(\mathfrak k = (\mathfrak k\cap\bar{\mathfrak u}) \oplus
   (\mathfrak k\cap\mathfrak l) \oplus (\mathfrak k\cap\mathfrak u)\) for the
   integral cocharacter, so \(Z + N \in \mathfrak k\) if and only if
   \(Z \in \mathfrak k\) and \(N \in \mathfrak k\), and the \(N\)-integral is
   \(dN(\mathfrak k\cap\mathfrak u) = 1\).

Multiplying by \(|D^G(e\,x)|^{1/2}\) gives the identity.

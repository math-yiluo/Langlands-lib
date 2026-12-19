# The quotient Iwasawa formula along the parabolic of an integral cocharacter

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146 after (4). For a Levi subgroup \(L\) and a
rational representative \(a\), Waldspurger integrates over
\(G_{X,sc}(F)\backslash G_{SC}(F)\) by writing \(g = l u k\) with
\(l \in L_{sc}(F)\), \(u \in U_{Q_L}(F)\), \(k \in K_{SC}\), the Haar measures
being those normalized by the hyperspecial integral model (§1). The statement
here is that integration formula, in quotient form, on the actual rational
points of a connected reductive group with a hyperspecial model.

## Setting

- \(F\) is a nonarchimedean local field and \(G\) a connected reductive group
  over \(F\) (`GroupScheme.IsConnectedReductive G`), with affine underlying
  scheme of finite type.
- `M : GroupScheme.IntegralModel 𝒪[F] F G` is an integral model whose special
  fibre over the residue field is connected reductive. Together with the
  reductivity of \(G\) this is the hyperspecial case: \(K = G(\mathcal O)\), the
  subgroup `M.integralPoints` of `GroupScheme.rationalPoints G`, is hyperspecial.
- \(\chi\) is a cocharacter of the integral model and \(\lambda\) its generic
  cocharacter `M.genericCocharacter χ`. The Library's `M.cellLevi χ` is the
  dynamic centralizer \(L = Z_G(\lambda)\) with inclusion `M.cellLeviHom χ`,
  and `IntegralModel.subgroupFunctorPoints (Dynamic.unipotent λ)` is the group
  \(U(F)\) of rational points of the dynamic unipotent radical
  \(U = U_G(\lambda)\). The parabolic \(P_G(\lambda) = LU\) plays the role of
  Waldspurger's \(Q_L\); the statement applies to \(Q_L\) whenever it is
  presented as \(P_G(\lambda)\) for a cocharacter \(\lambda\) coming from the
  integral model, which is how good position of \(K\) with respect to \(L\)
  enters.
- Rational points carry the topology `rationalPointTopology F` and its Borel
  \(\sigma\)-algebra; \(U(F)\), \(K\) and the subgroups \(H\), \(H_L\) carry the
  subspace structures. The affineness and finite-type instance arguments for
  \(L\) hold for any closed subgroup of \(G\) and only make these structures
  available.

## Statement

`LeviIwasawaStatement` asserts the following. Let \(dg\), \(dl\), \(du\) be Haar
measures on \(G(F)\), \(L(F)\), \(U(F)\) with
\(dg(K) = 1\), \(dl(L(F)\cap K) = 1\) and \(du(U(F)\cap K) = 1\), and let
\(dk\) be the restriction of \(dg\) to \(K\) (a probability measure). Let
\(H \le G(F)\) be closed and \(H_L \le L(F)\) with \(H\) equal to the image of
\(H_L\). Let \(dh\), \(dh_L\) be left and right invariant Haar measures on \(H\)
and \(H_L\) with \(dh\) the image of \(dh_L\), and let \(\nu\), \(\nu_L\) be
quotient measures on \(H\backslash G(F)\) and \(H_L\backslash L(F)\) compatible
with \((dg, dh)\) and \((dl, dh_L)\) in the sense of
`QuotientIntegration.IsCompatible`. Then for every measurable
\(\Phi \colon H\backslash G(F) \to [0,\infty]\),
\[
\int_{H\backslash G(F)} \Phi\,d\nu
  = \int_{H_L\backslash L(F)} \int_{U(F)} \int_K \Phi(H\,l\,u\,k)\,dk\,du\,d\nu_L(l).
\]

In Lean the coset \(H\,l\,u\,k\) is formed from the representative
`p.out` of the class `p` of \(l\) in \(H_L\backslash L(F)\); it does not depend
on the representative because the image of \(H_L\) lies in \(H\).

In §4.4 the group is \(G_{SC}\), \(H = G_{X,sc}(F)\) is the stabilizer of
\(X_{SC}\), which lies in \(L_{sc}(F)\), and \(H_L\) is the same group seen in
\(L_{sc}(F)\).

## Mathematical justification

The left Haar measure of \(P(F) = L(F)\ltimes U(F)\) is \(dl\,du\) in the
coordinates \(p = lu\). Since \(G(F) = P(F)K\)
(`range_mul_integralPoints_eq_univ_of_cocharacter`) and \(G(F)\) is unimodular,
\(dg = c\,dl\,du\,dk\) for some constant \(c\). Testing on \(1_K\) gives
\(1 = c\,(dl\,du)(P(F)\cap K)\), and \(P(F)\cap K = (L(F)\cap K)(U(F)\cap K)\)
because the parabolic, Levi and unipotent radical of the integral cocharacter
are smooth closed subgroups of the integral model. Hence \(c = 1\). The quotient
form follows by unfolding \(\nu\) and \(\nu_L\) along \(H \cong H_L\).

# Connected families in centralizers of regular elements

`Langlands.Ngo.regularCentralizerPaths` proves
[`RegularCentralizerPathsStatement`](RegularCentralizerPaths.md), a geometric
point form of the component assertion of Ngô Bảo Châu, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §2.3,
Proposition 2.3.1 and Corollary 2.3.2, p. 32.

Let \(k\) be algebraically closed and let the affine group \(G\) over \(k\)
carry a split pinning \(p\) with `GoodCharacteristic k p.base`. Let \(X\) be
a Lie element of \(G\) whose centralizer \(I_X=\) `Lie.elementCentralizer G X`
is represented by \(H\to G\) with \(\dim H\) equal to the rank of the
character lattice of the pinned torus \(T\). For every \(g\in I_X(k)\) the
theorem produces a point \(z\) of the scheme-theoretic centre `center G` and a
finite chain of connected families in the subgroup functor \(I_X\) from \(g\)
to \(z\) (`SubgroupFunctor.JoinedByFamilies`).

The proof writes \(X\) in a normal form \(\operatorname{Ad}(v)(t+n)\),
contracts a centralizing point onto the torus along an affine line, and
then moves the torus point to the centre along cocharacters. The regularity
and good characteristic hypotheses are used only through the normal form
and the Borel containment.

## Reduction to the normal form

The pinning makes \(G\) smooth (`p.isConnectedReductive.smooth`). The theorem
`regularCentralizerNormalForm` gives \(v\in G(k)\), a Lie element \(t\) of
principal degree zero and a finite set \(S\) of simple roots such that,
with \(n=\) `partialPrincipalPlus p S` the sum of the pinned root vectors of
\(S\),
\[
  [t,n]=0,\qquad \operatorname{Ad}(v)(t+n)=X,
\]
and the centralizer of \(t+n\) again has a representative of dimension equal
to the rank.

The private lemma `paths_of_conjugate` reduces the theorem for
\(\operatorname{Ad}(v)(t+n)\) to the theorem for \(t+n\). Given
\(g\in I_{\operatorname{Ad}(v)Y}(k)\), the lemma `conj_mem_of_mem` puts
\(v^{-1}gv\) in \(I_Y(k)\). A chain from \(v^{-1}gv\) to a central \(z\) in
\(I_Y\) is carried by `joinedByFamilies_conjugate` to a chain from \(g\) to
\(vzv^{-1}\) in \(I_{\operatorname{Ad}(v)Y}\). Since \(z\) is central,
`commute_of_mem_center` gives \(vzv^{-1}=z\).

## Conjugating connected families

For a rational point \(v\), the private definition `basePoint` views \(v\)
as a point over the base, and `G.constantPoint` pulls it back to every test.
The lemma `constant_eq` identifies this constant point on an affine test
\(\operatorname{Spec}A\) with the scalar extension \(v_A\) of \(v\).

The lemma `conjugate_mem` shows: if \(q\in I_Y(T)\) for a test \(T\), then
the conjugate of \(q\) by the constant point of \(v\) lies in
\(I_{\operatorname{Ad}(v)Y}(T)\). On an affine refinement
\(a\colon\operatorname{Spec}A\to T\), `constantPoint_naturality`,
`constant_eq` and `Lie.commute_constant_iff` turn the membership condition
into the equation
\[
  \operatorname{Ad}\bigl(v_A\,(a\circ q)\,v_A^{-1}\bigr)
  \bigl(\operatorname{Ad}(v)Y\bigr)_A=\bigl(\operatorname{Ad}(v)Y\bigr)_A .
\]
By `adjoint_naturality` the right side is \(\operatorname{Ad}(v_A)Y_A\). The
equation then follows from \(\operatorname{Ad}(a\circ q)Y_A=Y_A\), which is
`Lie.mem_elementCentralizer_adjoint_iff`, by the algebra of
`adjoint_conj_fixed`.

The theorem `joinedByFamilies_conjugate` lifts a chain link by link along
\(x\mapsto vxv^{-1}\) (`Relation.ReflTransGen.lift`). A link is a family
\(q\) over a preconnected parameter scheme \(T\) with rational points \(a,b\)
of \(T\) specializing to \(x\) and \(y\). The conjugated family over the same
\(T\) belongs to \(I_{\operatorname{Ad}(v)Y}\) by `conjugate_mem`. At \(a\)
and \(b\) it specializes to \(vxv^{-1}\) and \(vyv^{-1}\), by the same
naturality and `Lie.affineMap_id`.

The lemma `conj_mem_of_mem` applies `conjugate_mem` to \(v^{-1}\) and
\(\operatorname{Ad}(v)Y\), using
\(\operatorname{Ad}(v^{-1})\operatorname{Ad}(v)Y=Y\).

## Borel containment and Jordan separation

Write \(B\) for the principal Borel `principalBorelHom p`. The theorem
`principalBorelIdentification` shows that \(B\) is a geometric Borel
subgroup. It also identifies `principalBorelLie p` with the sum of the
principal grades \(m\ge 0\) and `principalUnipotentLie p` with the sum of the
grades \(m\ge 1\). By the first part of `partialPrincipalTorus`, \(n\) has
principal degree one. So \(t+n\) lies in the Lie algebra of \(B\), and \(n\)
lies in the Lie algebra of the positive unipotent subgroup.

The theorem `regularCentralizerBorel` applies to \(t+n\) and gives
\(I_{t+n}\le\) `SubgroupFunctor.range (principalBorelHom p)`. By
`Dynamic.Affine.isRepresentedBy_parabolicHom`, every point of
\(I_{t+n}(k)\) therefore lies in the positive parabolic
`Dynamic.parabolic p.positiveGm`.

Two auxiliary theorems check the hypotheses of the Jordan equality.

- `isSemisimple_of_mem_principalGrade_zero`. By definition the principal
  grade zero is the Lie algebra of the range of the torus inclusion.
  `SubgroupFunctor.lie_eq_range` writes \(t\) as the image of a tangent
  vector of the split torus. That vector is semisimple by
  `Lie.isSemisimpleElement_of_isSplitTorus`, and semisimplicity passes to its
  image in \(G\).
- `isNilpotent_of_mem_principalUnipotentLie`. By definition
  `principalUnipotentLie p` is the Lie algebra of the range of the positive
  unipotent subgroup `p.positiveUnipotentHom`, so in the same way \(n\) is the
  image of a tangent vector of that subgroup. For a matrix
  representation \(\rho\) of \(G\), `MatrixRepresentation.tangentMatrix_restrict`
  computes the differential of \(\rho\) at \(n\) as that of the restriction of
  \(\rho\) to this unipotent subgroup. That differential is nilpotent by
  `MatrixRepresentation.isNilpotent_tangentMatrix_of_isUnipotent`.

Since \([t,n]=0\), `Lie.jordanCentralizer` gives
\[
  I_{t+n}=I_t\sqcap I_n
\]
as subgroup functors. By `principalGrade_zero_eq_weightSpace`, \(t\) has
weight zero for the pinned torus.

## Contraction to the torus and paths to the centre

The theorem `partialCentralizerPaths_of` takes the statements proved by
`jointCentralizerContraction`, `partialPrincipalTorus` and
`simpleRootKernelPaths` as hypotheses. Let \(F=I_t\sqcap I_n\) and let
\(g\in F(k)\) lie in the positive parabolic. By `fixed_of_mem`, \(g\) fixes
\(t\) and \(n\) under the adjoint action.

The joint contraction gives a point \(q\) of \(F\) over the polynomial ring
\(k[X]\) with \(q(1)=g\) and \(q(0)=i(z)\) for a rational point \(z\) of the
torus, where \(i\) is the torus inclusion. The lemma
`joinedByFamilies_of_polynomial` makes \(q\) a single connected family: its
parameter scheme \(\operatorname{Spec}k[X]\) is preconnected, and the
specializations at \(1\) and \(0\) are the evaluations `Polynomial.aeval`.
Thus \(g\) is joined to \(i(z)\) in \(F\), and \(i(z)\in F(k)\) because \(F\)
is stable under pullback.

Since \(i(z)\in I_n(k)\), the third part of `partialPrincipalTorus` gives
\(\alpha(z)=1\) for every \(\alpha\in S\). Let \(\nu\) be a cocharacter of the
torus with \(\langle\alpha,\nu\rangle=0\) for all \(\alpha\in S\). Its image
in \(G\) lies in \(F\):

- in \(I_t\), by `mem_of_zeroWeight`. On each affine refinement the weight
  equation for \(t\) with the trivial character value says that every torus
  point fixes \(t\), and `Lie.commute_constant_iff` converts this into the
  commutation condition of the centralizer;
- in \(I_n\), by the second part of `partialPrincipalTorus`. Its hypothesis
  \(\alpha\circ\nu=1\) for \(\alpha\in S\) is `pairing_zero_comp`: a zero
  pairing makes \(\nu\circ\alpha\) the zero endomorphism of
  \(\mathbb G_m\) (`gmEndEquiv`), and on points the zero homomorphism is
  trivial (`comp_groupHom_comp`, `comp_groupHom_zero`).

Now `simpleRootKernelPaths`, applied to \(S\), \(F\) and \(z\), gives a
central point \(y\) joined to \(i(z)\) in \(F\). Concatenating the two
chains joins \(g\) to \(y\).

## The main theorem

`regularCentralizerPaths` assembles these steps. After the reduction to
\(t+n\), it takes \(g\in I_{t+n}(k)\), puts \(g\) in the positive parabolic
by the Borel containment, and rewrites \(I_{t+n}\) as \(I_t\sqcap I_n\) by the
Jordan equality, both in the hypothesis on \(g\) and in the conclusion. It
then applies `partialCentralizerPaths_of` with the published theorems
`jointCentralizerContraction`, `partialPrincipalTorus` and
`simpleRootKernelPaths`.

## Relation to Ngô's argument

Ngô proves Proposition 2.3.1, connectedness of the fibres of the regular
centralizer when the centre of \(G\) is connected, by Jordan decomposition
\(x=s+n\). The centralizer \(G_s\) is connected reductive with connected
centre, and Springer's theorem on the centralizer of a regular nilpotent
element applies to \(n\) in \(\operatorname{Lie}(G_s)\). Corollary 2.3.2
deduces surjectivity of \(\pi_0(Z_G)\to\pi_0(I_x)\) from the exact sequence
\(1\to Z_G\to I_x\to I^{\mathrm{ad}}_x\to 1\) and connectedness of
\(I^{\mathrm{ad}}_x\).

The Lean proof keeps the Jordan decomposition, in the normal form \(t+n\)
and the equality \(I_{t+n}=I_t\sqcap I_n\). It uses neither Springer's
theorem nor the adjoint group. Instead it joins each rational point
directly to the centre. The contraction by the positive cocharacter, for
which \(t\) and \(n\) are weight vectors, joins the point to a torus point;
cocharacter families orthogonal to \(S\) then join that torus point to the
centre. The conclusion is a statement about rational points and chains of
connected families. The theorem `connectedFamilies` in
`Langlands.GroupScheme.ConnectedFamiliesProof` proves
`ConnectedFamiliesStatement`, which turns such chains into surjectivity on
connected components.
